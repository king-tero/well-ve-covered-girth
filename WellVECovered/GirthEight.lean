import WellVECovered.EfficientDom

/-!
# Complete Characterization of Well-ve-Covered Graphs of Girth ≥ 8

This file resolves **Conjecture 5.5** (`conj:no-girth-eight`) of Büyükçolak and Kuenzel
(arXiv:2612.08962v1, Dec 2026) by proving the characterization:

> **Theorem (`wellVECovered_girth_ge_eight_iso_cycleGraph9`, `wellVECovered_girth_ge_eight_iff_iso_cycleGraph9`):**
> Every finite connected graph `G` with `δ(G) ≥ 2` is well-ve-covered with `g(G) ≥ 8`
> if and only if `G` is isomorphic to `C_9` (`SimpleGraph.cycleGraph 9`).

Consequences proved here:
* `no_wellVECovered_girth_8`: Conjecture 5.5 of Büyükçolak & Kuenzel — there is no connected
  well-ve-covered graph with `δ(G) ≥ 2` and `g(G) = 8`.
* `no_wellVECovered_girth_ge_10`: Every connected well-ve-covered graph with `δ(G) ≥ 2` has `g(G) ≤ 9`.
* `no_wellVECovered_delta3_girth_ge_8`: Every connected well-ve-covered graph with `δ(G) ≥ 3` has `g(G) ≤ 7`.
* `proper_wellVECovered_girth_le_7`: Every connected proper well-ve-covered graph with `δ(G) ≥ 2`
  has `g(G) ≤ 7` (improving the bound of 8 from Corollary 5.3 of arXiv:2612.08962v1).
-/

open SimpleGraph Finset

namespace WellVECovered

variable {V : Type*} [Fintype V] [DecidableEq V]

section Helpers

variable {G : SimpleGraph V}

/-- If `G.degree v = 2` and `a, b` are two distinct neighbors of `v`, then `N(v) = {a, b}`. -/
lemma neighborFinset_eq_pair_of_deg_two [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v = 2) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr ha
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hb
  have hcard : (G.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- If a connected graph contains 9 distinct vertices forming a 9-cycle and every vertex on
    the cycle has degree 2, then `G ≃g SimpleGraph.cycleGraph 9`. -/
lemma connected_nine_cycle_deg_two_iso_cycleGraph9 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (v : Fin 9 → V)
    (hinj : Function.Injective v)
    (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (hdeg2 : ∀ i : Fin 9, G.degree (v i) = 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 9) := by
  -- For every i : Fin 9, N(v i) = {v (i - 1), v (i + 1)}
  have hnbr : ∀ i : Fin 9, G.neighborFinset (v i) = {v (i - 1), v (i + 1)} := by
    intro i
    have h1 : G.Adj (v i) (v (i - 1)) := by
      have h := hadj (i - 1)
      simpa [sub_add_cancel] using h.symm
    have h2 : G.Adj (v i) (v (i + 1)) := hadj i
    have hne : v (i - 1) ≠ v (i + 1) := by
      intro heq
      have hne_fin : ∀ k : Fin 9, k - 1 ≠ k + 1 := by decide
      exact hne_fin i (hinj heq)
    exact neighborFinset_eq_pair_of_deg_two (hdeg2 i) h1 h2 hne
  -- Every vertex adjacent to v i is in Set.range v
  have hclosed : ∀ (i : Fin 9) (w : V), G.Adj (v i) w → w ∈ Set.range v := by
    intro i w hw
    have hw' : w ∈ G.neighborFinset (v i) := (SimpleGraph.mem_neighborFinset G _ _).mpr hw
    rw [hnbr i] at hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨i - 1, rfl⟩
    · exact ⟨i + 1, rfl⟩
  -- By connectedness, Set.range v = Set.univ (i.e. v is surjective)
  have hsurj : Function.Surjective v := by
    intro w
    obtain ⟨p⟩ := hconn (v 0) w
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ Set.range v → b ∈ Set.range v := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy q ih =>
        intro hx
        rcases hx with ⟨i, rfl⟩
        exact ih (hclosed i y hxy)
    exact hwalk p ⟨0, rfl⟩
  let e : Fin 9 ≃ V := Equiv.ofBijective v ⟨hinj, hsurj⟩
  refine ⟨⟨e.symm, ?_⟩⟩
  intro x y
  obtain ⟨i, rfl⟩ := hsurj x
  obtain ⟨j, rfl⟩ := hsurj y
  have hei : e.symm (v i) = i := e.symm_apply_apply i
  have hej : e.symm (v j) = j := e.symm_apply_apply j
  rw [hei, hej, SimpleGraph.cycleGraph_adj]
  have hmem : G.Adj (v i) (v j) ↔ v j ∈ G.neighborFinset (v i) :=
    (SimpleGraph.mem_neighborFinset G (v i) (v j)).symm
  rw [hmem, hnbr i]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left
      have hj : j = i - 1 := (by decide : ∀ a b : Fin 9, a - b = 1 → b = a - 1) i j h
      rw [hj]
    · right
      have hj : j = i + 1 := (by decide : ∀ a b : Fin 9, b - a = 1 → b = a + 1) i j h
      rw [hj]
  · rintro (h | h)
    · have hj : j = i - 1 := hinj h
      left; subst hj; exact (by decide : ∀ a : Fin 9, a - (a - 1) = 1) i
    · have hj : j = i + 1 := hinj h
      right; subst hj; exact (by decide : ∀ a : Fin 9, (a + 1) - a = 1) i

omit [DecidableEq V] in
/-- A 9-cycle graph `cycleGraph 9` has every vertex of degree 2. -/
lemma degree_eq_two_of_iso_cycleGraph9 [DecidableRel G.Adj]
    (hiso : Nonempty (G ≃g SimpleGraph.cycleGraph 9)) (v : V) : G.degree v = 2 := by
  obtain ⟨e⟩ := hiso
  rw [← e.degree_eq v]
  have hv : ∀ x : Fin 9, (SimpleGraph.cycleGraph 9).degree x = 2 := by decide
  exact hv (e v)

end Helpers

section ClaimA

variable {G : SimpleGraph V}

/-- Structure bundling a 9-cycle `(d, a, x, e, p, q, f, y, b)` through three distinct centers
    `d, e, f ∈ D` with `deg(d) = deg(e) = 2`. -/
structure NineCycleTwoLow (G : SimpleGraph V) (D : Finset V) where
  d : V
  a : V
  x : V
  e : V
  p : V
  q : V
  f : V
  y : V
  b : V
  hdD : d ∈ D
  heD : e ∈ D
  hfD : f ∈ D
  hde : d ≠ e
  hdf : d ≠ f
  hef : e ≠ f
  hda : G.Adj d a
  hax : G.Adj a x
  hex : G.Adj e x
  hep : G.Adj e p
  hpq : G.Adj p q
  hfq : G.Adj f q
  hfy : G.Adj f y
  hby : G.Adj b y
  hdb : G.Adj d b
  hab : a ≠ b
  hxp : x ≠ p
  hqy : q ≠ y

omit [Fintype V] [DecidableEq V] in
/-- Helper: given a `NineCycleTwoLow` in an efficient dominating set `D`, the 9 vertices are
    pairwise distinct! -/
lemma NineCycleTwoLow.toFin9_inj {D : Finset V} (heff : IsEfficientDom G D)
    (C : NineCycleTwoLow G D) :
    let v : Fin 9 → V := ![C.d, C.a, C.x, C.e, C.p, C.q, C.f, C.y, C.b]
    Function.Injective v := by
  intro v i j hij
  have hde := fun u w hu hw => efficientDom_closed_disjoint heff C.hdD C.heD C.hde (x := u) (y := w) hu hw
  have hdf := fun u w hu hw => efficientDom_closed_disjoint heff C.hdD C.hfD C.hdf (x := u) (y := w) hu hw
  have hef := fun u w hu hw => efficientDom_closed_disjoint heff C.heD C.hfD C.hef (x := u) (y := w) hu hw
  have h01 := C.hda.ne; have h08 := C.hdb.ne; have h18 := C.hab
  have h23 := C.hex.symm.ne; have h34 := C.hep.ne; have h24 := C.hxp
  have h56 := C.hfq.symm.ne; have h67 := C.hfy.ne; have h57 := C.hqy
  fin_cases i <;> fin_cases j <;> simp only [v] at hij ⊢
  all_goals first
    | rfl
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h08 hij).elim | exact (h08 hij.symm).elim
    | exact (h18 hij).elim | exact (h18 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim
    | exact (h34 hij).elim | exact (h34 hij.symm).elim
    | exact (h24 hij).elim | exact (h24 hij.symm).elim
    | exact (h56 hij).elim | exact (h56 hij.symm).elim
    | exact (h67 hij).elim | exact (h67 hij.symm).elim
    | exact (h57 hij).elim | exact (h57 hij.symm).elim
    | exact (hde _ _ (by first | exact Or.inl rfl | exact Or.inr C.hda | exact Or.inr C.hdb)
        (by first | exact Or.inl rfl | exact Or.inr C.hex | exact Or.inr C.hep) hij).elim
    | exact (hde _ _ (by first | exact Or.inl rfl | exact Or.inr C.hda | exact Or.inr C.hdb)
        (by first | exact Or.inl rfl | exact Or.inr C.hex | exact Or.inr C.hep) hij.symm).elim
    | exact (hdf _ _ (by first | exact Or.inl rfl | exact Or.inr C.hda | exact Or.inr C.hdb)
        (by first | exact Or.inl rfl | exact Or.inr C.hfq | exact Or.inr C.hfy) hij).elim
    | exact (hdf _ _ (by first | exact Or.inl rfl | exact Or.inr C.hda | exact Or.inr C.hdb)
        (by first | exact Or.inl rfl | exact Or.inr C.hfq | exact Or.inr C.hfy) hij.symm).elim
    | exact (hef _ _ (by first | exact Or.inl rfl | exact Or.inr C.hex | exact Or.inr C.hep)
        (by first | exact Or.inl rfl | exact Or.inr C.hfq | exact Or.inr C.hfy) hij).elim
    | exact (hef _ _ (by first | exact Or.inl rfl | exact Or.inr C.hex | exact Or.inr C.hep)
        (by first | exact Or.inl rfl | exact Or.inr C.hfq | exact Or.inr C.hfy) hij.symm).elim

/-- Case A1: If all three centers `d, e, f` on a 9-cycle in `D` have degree 2, then
    `G ≃g cycleGraph 9` (needs girth ≥ 7). -/
lemma nine_cycle_three_deg_two_iso_cycleGraph9 [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (C : NineCycleTwoLow G D)
    (hdeg_d : G.degree C.d = 2) (hdeg_e : G.degree C.e = 2) (hdeg_f : G.degree C.f = 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 9) := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hCd : G.neighborFinset C.d = {C.a, C.b} :=
    neighborFinset_eq_pair_of_deg_two hdeg_d C.hda C.hdb C.hab
  have hCe : G.neighborFinset C.e = {C.x, C.p} :=
    neighborFinset_eq_pair_of_deg_two hdeg_e C.hex C.hep C.hxp
  have hCf : G.neighborFinset C.f = {C.q, C.y} :=
    neighborFinset_eq_pair_of_deg_two hdeg_f C.hfq C.hfy C.hqy
  let U : Finset V := {C.d, C.e, C.f}
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact C.hdD; exact C.heD; exact C.hfD
  have hUcard : U.card = 3 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [C.hde, C.hdf]),
      Finset.card_insert_of_notMem (by simp [C.hef]), Finset.card_singleton]
  have hde_disj : ∀ u w, (u = C.d ∨ G.Adj C.d u) → (w = C.e ∨ G.Adj C.e w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hdD C.heD C.hde hu hw
  have hdf_disj : ∀ u w, (u = C.d ∨ G.Adj C.d u) → (w = C.f ∨ G.Adj C.f w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hdD C.hfD C.hdf hu hw
  have hef_disj : ∀ u w, (u = C.e ∨ G.Adj C.e u) → (w = C.f ∨ G.Adj C.f w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.heD C.hfD C.hef hu hw
  -- Helper: given triple {s₁, s₂, s₃} in C_d × C_e × C_f dominating all 9 cycle vertices,
  -- prove deg s₁ = deg s₂ = deg s₃ = 2!
  have hshift : ∀ (s₁ s₂ s₃ : V),
      G.Adj C.d s₁ → G.Adj C.e s₂ → G.Adj C.f s₃ →
      ¬G.Adj s₁ s₂ → ¬G.Adj s₁ s₃ → ¬G.Adj s₂ s₃ →
      (∀ w, w ∈ ({C.d, C.a, C.x, C.e, C.p, C.q, C.f, C.y, C.b} : Finset V) →
        IsDominatedBy G ({s₁, s₂, s₃} : Finset V) w) →
      G.degree s₁ = 2 ∧ G.degree s₂ = 2 ∧ G.degree s₃ = 2 := by
    intro s₁ s₂ s₃ hs₁ hs₂ hs₃ h12 h13 h23 hdom9
    let T : Finset V := {s₁, s₂, s₃}
    let D' : Finset V := (D \ U) ∪ T
    have hdisj : Disjoint (D \ U) T := by
      rw [Finset.disjoint_left]
      intro u hu huT
      have huD := (Finset.mem_sdiff.mp hu).1
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with rfl | rfl | rfl
      · exact heff.1 C.d C.hdD u huD hs₁
      · exact heff.1 C.e C.heD u huD hs₂
      · exact heff.1 C.f C.hfD u huD hs₃
    have hD'ind : IsIndep G D' := by
      intro u hu w hw huw
      rcases Finset.mem_union.mp hu with huD | huT <;> rcases Finset.mem_union.mp hw with hwD | hwT
      · exact heff.1 u (Finset.mem_sdiff.mp huD).1 w (Finset.mem_sdiff.mp hwD).1 huw
      · have huD' := (Finset.mem_sdiff.mp huD).1
        have huU := (Finset.mem_sdiff.mp huD).2
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at huU
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl
        · exact efficientDom_closed_disjoint heff huD' C.hdD huU.1 (Or.inr huw) (Or.inr hs₁) rfl
        · exact efficientDom_closed_disjoint heff huD' C.heD huU.2.1 (Or.inr huw) (Or.inr hs₂) rfl
        · exact efficientDom_closed_disjoint heff huD' C.hfD huU.2.2 (Or.inr huw) (Or.inr hs₃) rfl
      · have hwD' := (Finset.mem_sdiff.mp hwD).1
        have hwU := (Finset.mem_sdiff.mp hwD).2
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hwU
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl
        · exact efficientDom_closed_disjoint heff hwD' C.hdD hwU.1 (Or.inr huw.symm) (Or.inr hs₁) rfl
        · exact efficientDom_closed_disjoint heff hwD' C.heD hwU.2.1 (Or.inr huw.symm) (Or.inr hs₂) rfl
        · exact efficientDom_closed_disjoint heff hwD' C.hfD hwU.2.2 (Or.inr huw.symm) (Or.inr hs₃) rfl
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT hwT
        rcases huT with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl
        all_goals first
          | exact G.ne_of_adj huw rfl
          | exact h12 huw | exact h12 huw.symm
          | exact h13 huw | exact h13 huw.symm
          | exact h23 huw | exact h23 huw.symm
    have hD'dom : IsDominating G D' := by
      intro w
      obtain ⟨h, hhD, hw_or, _⟩ := efficientDom_exists_center heff w
      by_cases hhU : h ∈ U
      · apply isDominatedBy_mono Finset.subset_union_right
        apply hdom9
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hhU
        rcases hhU with rfl | rfl | rfl
        · rcases hw_or with rfl | hadj
          · simp
          · have : w ∈ G.neighborFinset C.d := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> simp
        · rcases hw_or with rfl | hadj
          · simp
          · have : w ∈ G.neighborFinset C.e := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> simp
        · rcases hw_or with rfl | hadj
          · simp
          · have : w ∈ G.neighborFinset C.f := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCf] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> simp
      · have hhD' : h ∈ D' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hw_or with rfl | hadj
        · exact Or.inl hhD'
        · exact Or.inr ⟨h, hhD', hadj⟩
    have hTcard : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by
            simp [hde_disj s₁ s₂ (Or.inr hs₁) (Or.inr hs₂), hdf_disj s₁ s₃ (Or.inr hs₁) (Or.inr hs₃)]),
        Finset.card_insert_of_notMem (by simp [hef_disj s₂ s₃ (Or.inr hs₂) (Or.inr hs₃)]),
        Finset.card_singleton]
    have hD'card : D'.card = D.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hUsub, hUcard, hTcard]
      have h3 : 3 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
      omega
    have hD'eff : IsEfficientDom G D' :=
      indep_dom_isEfficientDom (hg.trans' (by decide)) hwvc hDmin hD'ind hD'dom hD'card
    have hsum := efficientDom_degree_sum_eq heff hD'eff hD'card.symm
    have hdiff1 : D \ D' = U := by
      ext v
      simp only [D', Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hvD, hnot⟩
        by_contra hvU
        exact hnot (Or.inl ⟨hvD, hvU⟩)
      · intro hvU
        refine ⟨hUsub hvU, ?_⟩
        rintro (⟨_, hvU'⟩ | hvT)
        · exact hvU' hvU
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with rfl | rfl | rfl
          · exact heff.1 C.d C.hdD v (hUsub hvU) hs₁
          · exact heff.1 C.e C.heD v (hUsub hvU) hs₂
          · exact heff.1 C.f C.hfD v (hUsub hvU) hs₃
    have hdiff2 : D' \ D = T := by
      ext v
      simp only [D', Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨hvD, _⟩ | hvT, hvD'⟩
        · exact (hvD' hvD).elim
        · exact hvT
      · intro hvT
        refine ⟨Or.inr hvT, fun hvD => ?_⟩
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact heff.1 C.d C.hdD v hvD hs₁
        · exact heff.1 C.e C.heD v hvD hs₂
        · exact heff.1 C.f C.hfD v hvD hs₃
    rw [hdiff1, hdiff2] at hsum
    have hsumU : ∑ v ∈ U, G.degree v = 6 := by
      simp only [U]
      rw [Finset.sum_insert (by simp [C.hde, C.hdf]), Finset.sum_insert (by simp [C.hef]),
        Finset.sum_singleton, hdeg_d, hdeg_e, hdeg_f]
      rfl
    have hsumT : ∑ v ∈ T, G.degree v = G.degree s₁ + G.degree s₂ + G.degree s₃ := by
      simp only [T]
      rw [Finset.sum_insert (by
            simp [hde_disj s₁ s₂ (Or.inr hs₁) (Or.inr hs₂), hdf_disj s₁ s₃ (Or.inr hs₁) (Or.inr hs₃)]),
        Finset.sum_insert (by simp [hef_disj s₂ s₃ (Or.inr hs₂) (Or.inr hs₃)]),
        Finset.sum_singleton]
      omega
    have hd1 := hdeg s₁; have hd2 := hdeg s₂; have hd3 := hdeg s₃
    omega
  -- Apply hshift to {a, p, y} and {b, x, q}
  have h1 : G.degree C.a = 2 ∧ G.degree C.p = 2 ∧ G.degree C.y = 2 := by
    refine hshift C.a C.p C.y C.hda C.hep C.hfy ?_ ?_ ?_ ?_
    · intro h; exact C.hxp (efficientDom_block_at_most_one_edge hg heff C.hdD C.heD C.hde
        C.hda C.hda C.hex C.hep C.hax h).2
    · intro h; exact C.hab (efficientDom_block_at_most_one_edge hg heff C.hdD C.hfD C.hdf
        C.hda C.hdb C.hfy C.hfy h C.hby).1
    · intro h; exact C.hqy (efficientDom_block_at_most_one_edge hg heff C.heD C.hfD C.hef
        C.hep C.hep C.hfq C.hfy C.hpq h).2
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨C.a, by simp, C.hda.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C.a, by simp, C.hax⟩
      · exact Or.inr ⟨C.p, by simp, C.hep.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C.p, by simp, C.hpq⟩
      · exact Or.inr ⟨C.y, by simp, C.hfy.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C.y, by simp, C.hby.symm⟩
  have h2 : G.degree C.b = 2 ∧ G.degree C.x = 2 ∧ G.degree C.q = 2 := by
    refine hshift C.b C.x C.q C.hdb C.hex C.hfq ?_ ?_ ?_ ?_
    · intro h; exact C.hab (efficientDom_block_at_most_one_edge hg heff C.hdD C.heD C.hde
        C.hda C.hdb C.hex C.hex C.hax h).1
    · intro h; exact C.hqy (efficientDom_block_at_most_one_edge hg heff C.hdD C.hfD C.hdf
        C.hdb C.hdb C.hfq C.hfy h C.hby).2
    · intro h; exact C.hxp (efficientDom_block_at_most_one_edge hg heff C.heD C.hfD C.hef
        C.hex C.hep C.hfq C.hfq h C.hpq).1
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨C.b, by simp, C.hdb.symm⟩
      · exact Or.inr ⟨C.x, by simp, C.hax.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C.x, by simp, C.hex.symm⟩
      · exact Or.inr ⟨C.q, by simp, C.hpq.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C.q, by simp, C.hfq.symm⟩
      · exact Or.inr ⟨C.b, by simp, C.hby⟩
      · exact Or.inl (by simp)
  -- All 9 vertices have degree 2 -> G ≃g cycleGraph 9!
  refine connected_nine_cycle_deg_two_iso_cycleGraph9 hconn
    ![C.d, C.a, C.x, C.e, C.p, C.q, C.f, C.y, C.b] (C.toFin9_inj heff) ?_ ?_
  · intro i; fin_cases i
    · exact C.hda
    · exact C.hax
    · exact C.hex.symm
    · exact C.hep
    · exact C.hpq
    · exact C.hfq.symm
    · exact C.hfy
    · exact C.hby.symm
    · exact C.hdb.symm
  · intro i; fin_cases i
    · exact hdeg_d
    · exact h1.1
    · exact h2.2.1
    · exact hdeg_e
    · exact h1.2.1
    · exact h2.2.2
    · exact hdeg_f
    · exact h1.2.2
    · exact h2.1

/-- Sublemma for Claim A at girth ≥ 8: Given a 9-cycle `(d, a, x, e, p, q, f, y, b)` with
    `deg(d) = deg(e) = 2` and `deg(f) ≥ 3`, for EVERY `t ∈ C_f \ {q, y}`, there exists a
    center `h ∈ D \ {d, e, f}` with `deg(h) = 2` and distinct `u, v ∈ C_h` such that
    `G.Adj a u` and `G.Adj v t`. -/
lemma claimA_unique_blocked [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (C : NineCycleTwoLow G D)
    (hdeg_d : G.degree C.d = 2) (hdeg_e : G.degree C.e = 2) (hdeg_f : 3 ≤ G.degree C.f)
    {t : V} (hft : G.Adj C.f t) (htq : t ≠ C.q) (hty : t ≠ C.y) :
    ∃ h ∈ D, h ≠ C.d ∧ h ≠ C.e ∧ h ≠ C.f ∧ G.degree h = 2 ∧
      ∃ u v, G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj C.a u ∧ G.Adj v t := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hCd : G.neighborFinset C.d = {C.a, C.b} :=
    neighborFinset_eq_pair_of_deg_two hdeg_d C.hda C.hdb C.hab
  have hCe : G.neighborFinset C.e = {C.x, C.p} :=
    neighborFinset_eq_pair_of_deg_two hdeg_e C.hex C.hep C.hxp
  have hde_disj : ∀ u w, (u = C.d ∨ G.Adj C.d u) → (w = C.e ∨ G.Adj C.e w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hdD C.heD C.hde hu hw
  have hdf_disj : ∀ u w, (u = C.d ∨ G.Adj C.d u) → (w = C.f ∨ G.Adj C.f w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hdD C.hfD C.hdf hu hw
  have hef_disj : ∀ u w, (u = C.e ∨ G.Adj C.e u) → (w = C.f ∨ G.Adj C.f w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.heD C.hfD C.hef hu hw
  -- Construct S_t = (D \ {d, e, f}) ∪ {a, b, p, t} of size |D| + 1
  let U : Finset V := {C.d, C.e, C.f}
  let T : Finset V := {C.a, C.b, C.p, t}
  let St : Finset V := (D \ U) ∪ T
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact C.hdD; exact C.heD; exact C.hfD
  have hUcard : U.card = 3 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [C.hde, C.hdf]),
      Finset.card_insert_of_notMem (by simp [C.hef]), Finset.card_singleton]
  have hTind : IsIndep G T := by
    have hno_ab : ¬G.Adj C.a C.b := efficientDom_block_indep (hg.trans' (by decide)) heff C.hda C.hdb
    have hno_ap : ¬G.Adj C.a C.p := fun h => C.hxp
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD C.heD C.hde
        C.hda C.hda C.hex C.hep C.hax h).2
    have hno_at : ¬G.Adj C.a t := fun h => C.hab
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD C.hfD C.hdf
        C.hda C.hdb hft C.hfy h C.hby).1
    have hno_bp : ¬G.Adj C.b C.p := fun h => C.hab
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD C.heD C.hde
        C.hda C.hdb C.hex C.hep C.hax h).1
    have hno_bt : ¬G.Adj C.b t := fun h => hty
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD C.hfD C.hdf
        C.hdb C.hdb hft C.hfy h C.hby).2
    have hno_pt : ¬G.Adj C.p t := fun h => htq
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.heD C.hfD C.hef
        C.hep C.hep hft C.hfq h C.hpq).2
    intro u hu w hw huw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.ne_of_adj huw rfl
      | exact hno_ab huw | exact hno_ab huw.symm
      | exact hno_ap huw | exact hno_ap huw.symm
      | exact hno_at huw | exact hno_at huw.symm
      | exact hno_bp huw | exact hno_bp huw.symm
      | exact hno_bt huw | exact hno_bt huw.symm
      | exact hno_pt huw | exact hno_pt huw.symm
  have hno_DT : ∀ h ∈ D \ U, ∀ s ∈ T, ¬G.Adj h s := by
    intro h hh s hs hadj
    have hhD := (Finset.mem_sdiff.mp hh).1
    have hhU := (Finset.mem_sdiff.mp hh).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact efficientDom_closed_disjoint heff hhD C.hdD hhU.1 (Or.inr hadj) (Or.inr C.hda) rfl
    · exact efficientDom_closed_disjoint heff hhD C.hdD hhU.1 (Or.inr hadj) (Or.inr C.hdb) rfl
    · exact efficientDom_closed_disjoint heff hhD C.heD hhU.2.1 (Or.inr hadj) (Or.inr C.hep) rfl
    · exact efficientDom_closed_disjoint heff hhD C.hfD hhU.2.2 (Or.inr hadj) (Or.inr hft) rfl
  have hdisj_DT : Disjoint (D \ U) T := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    have hvD := (Finset.mem_sdiff.mp hv).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | rfl | rfl | rfl
    · exact heff.1 C.d C.hdD C.a hvD C.hda
    · exact heff.1 C.d C.hdD C.b hvD C.hdb
    · exact heff.1 C.e C.heD C.p hvD C.hep
    · exact heff.1 C.f C.hfD v hvD hft
  have hSt_ind : IsIndep G St := by
    intro u hu w hw huw
    rcases Finset.mem_union.mp hu with huD | huT <;> rcases Finset.mem_union.mp hw with hwD | hwT
    · exact heff.1 u (Finset.mem_sdiff.mp huD).1 w (Finset.mem_sdiff.mp hwD).1 huw
    · exact hno_DT u huD w hwT huw
    · exact hno_DT w hwD u huT huw.symm
    · exact hTind u huT w hwT huw
  have hSt_ve : IsVEDominating G St := by
    rw [isVEDominating_iff_indep_undom]
    intro u w hu hw huw
    have hloc : ∀ v, ¬IsDominatedBy G St v → G.Adj C.f v := by
      intro v hv
      obtain ⟨h, hhD, hv_or, _⟩ := efficientDom_exists_center heff v
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hhU
        rcases hhU with rfl | rfl | rfl
        · rcases hv_or with rfl | hadj
          · exact (hv (Or.inr ⟨C.a, Finset.mem_union_right _ (by simp [T]), C.hda.symm⟩)).elim
          · have hm : v ∈ G.neighborFinset C.d := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCd] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact (hv (Or.inl (Finset.mem_union_right _ (by simp [T])))).elim
            · exact (hv (Or.inl (Finset.mem_union_right _ (by simp [T])))).elim
        · rcases hv_or with rfl | hadj
          · exact (hv (Or.inr ⟨C.p, Finset.mem_union_right _ (by simp [T]), C.hep.symm⟩)).elim
          · have hm : v ∈ G.neighborFinset C.e := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCe] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact (hv (Or.inr ⟨C.a, Finset.mem_union_right _ (by simp [T]), C.hax⟩)).elim
            · exact (hv (Or.inl (Finset.mem_union_right _ (by simp [T])))).elim
        · rcases hv_or with rfl | hadj
          · exact (hv (Or.inr ⟨t, Finset.mem_union_right _ (by simp [T]), hft.symm⟩)).elim
          · exact hadj
      · exfalso
        have hhS : h ∈ St := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hv_or with rfl | hadj
        · exact hv (Or.inl hhS)
        · exact hv (Or.inr ⟨h, hhS, hadj⟩)
    exact efficientDom_block_indep (hg.trans' (by decide)) heff (hloc u hu) (hloc w hw) huw
  -- Every s ∈ T has a private neighbor in St: a->x, b->y, p->e, t->f
  have hT_priv : ∀ s ∈ T, (privNbrs G St s).Nonempty := by
    intro s hsT
    have hs : s ∈ St := Finset.mem_union_right _ hsT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
    rcases hsT with h1 | h1 | h1 | h1
    · subst s
      refine ⟨C.x, (mem_privNbrs_iff_not_dom hSt_ind hs).mpr ⟨C.hax, ?_⟩⟩
      rintro (hx_in | ⟨d', hd', hd'x⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hx_in) with hxD | hxT
        · exact heff.1 C.e C.heD C.x (Finset.mem_sdiff.mp hxD).1 C.hex
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with h2 | h2 | h2 | h2
          · exact C.hax.ne h2.symm
          · exact hde_disj C.b C.x (Or.inr C.hdb) (Or.inr C.hex) h2.symm
          · exact C.hxp h2
          · exact hef_disj C.x t (Or.inr C.hex) (Or.inr hft) h2
      · have hd'ne : d' ≠ C.a := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · have hd'e : d' ≠ C.e := fun h => (Finset.mem_sdiff.mp hd'D).2 (by simp [U, h])
          exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 C.heD hd'e
            (Or.inr hd'x) (Or.inr C.hex) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · exact hd'ne h2
          · subst d'; exact C.hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              C.hdD C.heD C.hde C.hda C.hdb C.hex C.hex C.hax hd'x).1
          · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff C.hep C.hex hd'x
          · subst d'; exact C.hxp (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              C.heD C.hfD C.hef C.hex C.hep hft C.hfq hd'x.symm C.hpq).1
    · subst s
      refine ⟨C.y, (mem_privNbrs_iff_not_dom hSt_ind hs).mpr ⟨C.hby, ?_⟩⟩
      rintro (hy_in | ⟨d', hd', hd'y⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hy_in) with hyD | hyT
        · exact heff.1 C.f C.hfD C.y (Finset.mem_sdiff.mp hyD).1 C.hfy
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with h2 | h2 | h2 | h2
          · exact hdf_disj C.a C.y (Or.inr C.hda) (Or.inr C.hfy) h2.symm
          · exact C.hby.ne h2.symm
          · exact hef_disj C.p C.y (Or.inr C.hep) (Or.inr C.hfy) h2.symm
          · exact hty h2.symm
      · have hd'ne : d' ≠ C.b := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · have hd'f : d' ≠ C.f := fun h => (Finset.mem_sdiff.mp hd'D).2 (by simp [U, h])
          exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 C.hfD hd'f
            (Or.inr hd'y) (Or.inr C.hfy) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact C.hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              C.hdD C.hfD C.hdf C.hda C.hdb C.hfy C.hfy hd'y C.hby).1
          · exact hd'ne h2
          · subst d'; exact C.hqy (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              C.heD C.hfD C.hef C.hep C.hep C.hfq C.hfy C.hpq hd'y).2
          · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff hft C.hfy hd'y
    · subst s
      refine ⟨C.e, (mem_privNbrs_iff_not_dom hSt_ind hs).mpr ⟨C.hep.symm, ?_⟩⟩
      rintro (he_in | ⟨d', hd', hd'e⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase he_in) with heD | heT
        · exact (Finset.mem_sdiff.mp heD).2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with h2 | h2 | h2 | h2
          · exact hde_disj C.a C.e (Or.inr C.hda) (Or.inl rfl) h2.symm
          · exact hde_disj C.b C.e (Or.inr C.hdb) (Or.inl rfl) h2.symm
          · exact C.hep.ne h2
          · exact hef_disj C.e t (Or.inl rfl) (Or.inr hft) h2
      · have hd'ne : d' ≠ C.p := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 C.e C.heD hd'e
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact hde_disj C.a C.a (Or.inr C.hda) (Or.inr hd'e.symm) rfl
          · subst d'; exact hde_disj C.b C.b (Or.inr C.hdb) (Or.inr hd'e.symm) rfl
          · exact hd'ne h2
          · subst d'; exact hef_disj t t (Or.inr hd'e.symm) (Or.inr hft) rfl
    · subst s
      refine ⟨C.f, (mem_privNbrs_iff_not_dom hSt_ind hs).mpr ⟨hft.symm, ?_⟩⟩
      rintro (hf_in | ⟨d', hd', hd'f⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hf_in) with hfD | hfT
        · exact (Finset.mem_sdiff.mp hfD).2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hfT
          rcases hfT with h2 | h2 | h2 | h2
          · exact hdf_disj C.a C.f (Or.inr C.hda) (Or.inl rfl) h2.symm
          · exact hdf_disj C.b C.f (Or.inr C.hdb) (Or.inl rfl) h2.symm
          · exact hef_disj C.p C.f (Or.inr C.hep) (Or.inl rfl) h2.symm
          · exact hft.ne h2
      · have hd'ne : d' ≠ t := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 C.f C.hfD hd'f
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact hdf_disj C.a C.a (Or.inr C.hda) (Or.inr hd'f.symm) rfl
          · subst d'; exact hdf_disj C.b C.b (Or.inr C.hdb) (Or.inr hd'f.symm) rfl
          · subst d'; exact hef_disj C.p C.p (Or.inr C.hep) (Or.inr hd'f.symm) rfl
          · exact hd'ne h2
  -- Compute |St| = |D| + 1, so St cannot be minimal; hence some h ∈ D \ U has no private neighbor in St!
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by
          simp [C.hab, hde_disj C.a C.p (Or.inr C.hda) (Or.inr C.hep),
            hdf_disj C.a t (Or.inr C.hda) (Or.inr hft)]),
      Finset.card_insert_of_notMem (by
          simp [hde_disj C.b C.p (Or.inr C.hdb) (Or.inr C.hep),
            hdf_disj C.b t (Or.inr C.hdb) (Or.inr hft)]),
      Finset.card_insert_of_notMem (by simp [hef_disj C.p t (Or.inr C.hep) (Or.inr hft)]),
      Finset.card_singleton]
  have hSt_card : St.card = D.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_DT, Finset.card_sdiff_of_subset hUsub, hUcard, hTcard]
    have h3 : 3 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  have hex_blocked : ∃ h ∈ D \ U, ∀ u, G.Adj h u → ∃ s ∈ T, G.Adj s u := by
    by_contra hno
    push Not at hno
    have hSt_min : IsMinIndepVEDom G St := by
      rw [isMinIndepVEDom_iff_privNbrs ⟨hSt_ind, hSt_ve⟩]
      intro s hs
      rcases Finset.mem_union.mp hs with hsD | hsT
      · obtain ⟨u, hsu, hnoT⟩ := hno s hsD
        refine ⟨u, (mem_privNbrs_iff_not_dom hSt_ind hs).mpr ⟨hsu, ?_⟩⟩
        rintro (hu_in | ⟨d', hd', hd'u⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hu_in) with huD | huT
          · exact heff.1 s (Finset.mem_sdiff.mp hsD).1 u (Finset.mem_sdiff.mp huD).1 hsu
          · exact hno_DT s hsD u huT hsu
        · have hd'ne : d' ≠ s := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
          · exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hsD).1
              (Finset.mem_sdiff.mp hd'D).1 hd'ne.symm (Or.inr hsu) (Or.inr hd'u) rfl
          · exact hnoT d' hd'T hd'u
      · exact hT_priv s hsT
    have heq := hwvc D St hDmin hSt_min
    omega
  obtain ⟨h, hh_sd, hblocked⟩ := hex_blocked
  have hhD : h ∈ D := (Finset.mem_sdiff.mp hh_sd).1
  have hhU := (Finset.mem_sdiff.mp hh_sd).2
  simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
  have hhd : h ≠ C.d := hhU.1
  have hhe : h ≠ C.e := hhU.2.1
  have hhf : h ≠ C.f := hhU.2.2
  have hd_h : ∀ u w, (u = C.d ∨ G.Adj C.d u) → (w = h ∨ G.Adj h w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hdD hhD hhd.symm hu hw
  have he_h : ∀ u w, (u = C.e ∨ G.Adj C.e u) → (w = h ∨ G.Adj h w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.heD hhD hhe.symm hu hw
  have hf_h : ∀ u w, (u = C.f ∨ G.Adj C.f u) → (w = h ∨ G.Adj h w) → u ≠ w :=
    fun _ _ hu hw => efficientDom_closed_disjoint heff C.hfD hhD hhf.symm hu hw
  -- Forbidden pairs hitting C_h: {a,b}, {a,p}, {b,t}, {p,t} (all cycle ≤ 7 or ≤ 1 edge)
  have hno_ap_h : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj C.a u₁ → G.Adj C.p u₂ → False := by
    intro u₁ u₂ hu₁ hu₂ hau₁ hpu₂
    by_cases hu : u₁ = u₂
    · subst hu
      exact no_cycle5 (hg.trans' (by decide)) C.hax C.hex.symm C.hep hpu₂ hau₁.symm
        (hde_disj C.a C.e (Or.inr C.hda) (Or.inl rfl))
        (hde_disj C.a C.p (Or.inr C.hda) (Or.inr C.hep))
        C.hxp (he_h C.x u₁ (Or.inr C.hex) (Or.inr hu₁)) (he_h C.e u₁ (Or.inl rfl) (Or.inr hu₁))
    · refine no_cycle7 hg C.hax C.hex.symm C.hep hpu₂ hu₂.symm hu₁ hau₁.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hde_disj C.a C.x (Or.inr C.hda) (Or.inr C.hex),
          hde_disj C.a C.e (Or.inr C.hda) (Or.inl rfl),
          hde_disj C.a C.p (Or.inr C.hda) (Or.inr C.hep),
          hd_h C.a u₂ (Or.inr C.hda) (Or.inr hu₂), hd_h C.a h (Or.inr C.hda) (Or.inl rfl),
          hd_h C.a u₁ (Or.inr C.hda) (Or.inr hu₁)⟩,
        ⟨C.hex.symm.ne, C.hxp, he_h C.x u₂ (Or.inr C.hex) (Or.inr hu₂),
          he_h C.x h (Or.inr C.hex) (Or.inl rfl), he_h C.x u₁ (Or.inr C.hex) (Or.inr hu₁)⟩,
        ⟨C.hep.ne, he_h C.e u₂ (Or.inl rfl) (Or.inr hu₂), hhe.symm,
          he_h C.e u₁ (Or.inl rfl) (Or.inr hu₁)⟩,
        ⟨he_h C.p u₂ (Or.inr C.hep) (Or.inr hu₂), he_h C.p h (Or.inr C.hep) (Or.inl rfl),
          he_h C.p u₁ (Or.inr C.hep) (Or.inr hu₁)⟩,
        ⟨hu₂.symm.ne, Ne.symm hu⟩, hu₁.ne⟩
  have hno_bt_h : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj C.b u₁ → G.Adj t u₂ → False := by
    intro u₁ u₂ hu₁ hu₂ hbu₁ htu₂
    by_cases hu : u₁ = u₂
    · subst hu
      exact no_cycle5 (hg.trans' (by decide)) C.hby C.hfy.symm hft htu₂ hbu₁.symm
        (hdf_disj C.b C.f (Or.inr C.hdb) (Or.inl rfl))
        (hdf_disj C.b t (Or.inr C.hdb) (Or.inr hft))
        hty.symm (hf_h C.y u₁ (Or.inr C.hfy) (Or.inr hu₁)) (hf_h C.f u₁ (Or.inl rfl) (Or.inr hu₁))
    · refine no_cycle7 hg C.hby C.hfy.symm hft htu₂ hu₂.symm hu₁ hbu₁.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hdf_disj C.b C.y (Or.inr C.hdb) (Or.inr C.hfy),
          hdf_disj C.b C.f (Or.inr C.hdb) (Or.inl rfl),
          hdf_disj C.b t (Or.inr C.hdb) (Or.inr hft),
          hd_h C.b u₂ (Or.inr C.hdb) (Or.inr hu₂), hd_h C.b h (Or.inr C.hdb) (Or.inl rfl),
          hd_h C.b u₁ (Or.inr C.hdb) (Or.inr hu₁)⟩,
        ⟨C.hfy.symm.ne, hty.symm, hf_h C.y u₂ (Or.inr C.hfy) (Or.inr hu₂),
          hf_h C.y h (Or.inr C.hfy) (Or.inl rfl), hf_h C.y u₁ (Or.inr C.hfy) (Or.inr hu₁)⟩,
        ⟨hft.ne, hf_h C.f u₂ (Or.inl rfl) (Or.inr hu₂), hhf.symm,
          hf_h C.f u₁ (Or.inl rfl) (Or.inr hu₁)⟩,
        ⟨hf_h t u₂ (Or.inr hft) (Or.inr hu₂), hf_h t h (Or.inr hft) (Or.inl rfl),
          hf_h t u₁ (Or.inr hft) (Or.inr hu₁)⟩,
        ⟨hu₂.symm.ne, Ne.symm hu⟩, hu₁.ne⟩
  have hno_pt_h : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj C.p u₁ → G.Adj t u₂ → False := by
    intro u₁ u₂ hu₁ hu₂ hpu₁ htu₂
    by_cases hu : u₁ = u₂
    · subst hu
      exact no_cycle5 (hg.trans' (by decide)) C.hpq C.hfq.symm hft htu₂ hpu₁.symm
        (hef_disj C.p C.f (Or.inr C.hep) (Or.inl rfl))
        (hef_disj C.p t (Or.inr C.hep) (Or.inr hft))
        htq.symm (hf_h C.q u₁ (Or.inr C.hfq) (Or.inr hu₁)) (hf_h C.f u₁ (Or.inl rfl) (Or.inr hu₁))
    · refine no_cycle7 hg C.hpq C.hfq.symm hft htu₂ hu₂.symm hu₁ hpu₁.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hef_disj C.p C.q (Or.inr C.hep) (Or.inr C.hfq),
          hef_disj C.p C.f (Or.inr C.hep) (Or.inl rfl),
          hef_disj C.p t (Or.inr C.hep) (Or.inr hft),
          he_h C.p u₂ (Or.inr C.hep) (Or.inr hu₂), he_h C.p h (Or.inr C.hep) (Or.inl rfl),
          he_h C.p u₁ (Or.inr C.hep) (Or.inr hu₁)⟩,
        ⟨C.hfq.symm.ne, htq.symm, hf_h C.q u₂ (Or.inr C.hfq) (Or.inr hu₂),
          hf_h C.q h (Or.inr C.hfq) (Or.inl rfl), hf_h C.q u₁ (Or.inr C.hfq) (Or.inr hu₁)⟩,
        ⟨hft.ne, hf_h C.f u₂ (Or.inl rfl) (Or.inr hu₂), hhf.symm,
          hf_h C.f u₁ (Or.inl rfl) (Or.inr hu₁)⟩,
        ⟨hf_h t u₂ (Or.inr hft) (Or.inr hu₂), hf_h t h (Or.inr hft) (Or.inl rfl),
          hf_h t u₁ (Or.inr hft) (Or.inr hu₁)⟩,
        ⟨hu₂.symm.ne, Ne.symm hu⟩, hu₁.ne⟩
  -- Uniqueness of hits in C_h from {a, b}, from {p}, and from {t}
  have ab_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → (G.Adj C.a u₁ ∨ G.Adj C.b u₁) →
      (G.Adj C.a u₂ ∨ G.Adj C.b u₂) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD hhD hhd.symm C.hda C.hda hu₁ hu₂ h1a h2a).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD hhD hhd.symm C.hda C.hdb hu₁ hu₂ h1a h2b).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD hhD hhd.symm C.hdb C.hda hu₁ hu₂ h1b h2a).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD hhD hhd.symm C.hdb C.hdb hu₁ hu₂ h1b h2b).2
  have p_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj C.p u₁ → G.Adj C.p u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 => (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.heD hhD hhe.symm C.hep C.hep hu₁ hu₂ h1 h2).2
  have t_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj t u₁ → G.Adj t u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 => (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hfD hhD hhf.symm hft hft hu₁ hu₂ h1 h2).2
  -- Show G.degree h = 2 (if ≥ 3, three distinct neighbors in C_h hit all three tags {a,b}, {p}, {t}, violating hno_pt_h!)
  have hdeg_h : G.degree h = 2 := by
    have hge2 := hdeg h
    by_contra hne2
    have hge3 : 3 ≤ (G.neighborFinset h).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset h).card)
    let rest := (G.neighborFinset h).erase u₁
    have hrest2 : 1 < rest.card := by simp only [rest, Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂', u₃, hu₃', hu23⟩ := Finset.one_lt_card.mp hrest2
    have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂').1.symm
    have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₃').1.symm
    have hu₁a := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
    have hu₂a := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu₂').2
    have hu₃a := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu₃').2
    -- Every u ∈ C_h has a neighbor in {a, b} ∪ {p} ∪ {t}. Since there are 3 distinct u's and
    -- each of {a, b}, {p}, {t} hits ≤ 1 vertex of C_h, BOTH {p} and {t} must hit C_h -> contradicts hno_pt_h!
    have hhit : ∀ u, G.Adj h u → (G.Adj C.a u ∨ G.Adj C.b u) ∨ G.Adj C.p u ∨ G.Adj t u := by
      intro u hu
      obtain ⟨s, hsT, hsu⟩ := hblocked u hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
      rcases hsT with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hsu)
      · exact Or.inl (Or.inr hsu)
      · exact Or.inr (Or.inl hsu)
      · exact Or.inr (Or.inr hsu)
    rcases hhit u₁ hu₁a with h1 | h1 | h1 <;>
      rcases hhit u₂ hu₂a with h2 | h2 | h2 <;>
      rcases hhit u₃ hu₃a with h3 | h3 | h3
    all_goals first
      | exact hu12 (ab_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (ab_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (ab_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hu12 (p_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (p_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (p_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hu12 (t_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (t_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (t_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hno_pt_h _ _ hu₁a hu₂a h1 h2
      | exact hno_pt_h _ _ hu₁a hu₃a h1 h3
      | exact hno_pt_h _ _ hu₂a hu₁a h2 h1
      | exact hno_pt_h _ _ hu₂a hu₃a h2 h3
      | exact hno_pt_h _ _ hu₃a hu₁a h3 h1
      | exact hno_pt_h _ _ hu₃a hu₂a h3 h2
  -- Now C_h = {u, v} with u ≠ v; classify which pair from T hits {u, v}!
  have hCh2 : 1 < (G.neighborFinset h).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_h]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hCh2
  have hhu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  have hhv := (SimpleGraph.mem_neighborFinset G _ _).mp hv
  obtain ⟨su, hsuT, hsu⟩ := hblocked u hhu
  obtain ⟨sv, hsvT, hsv⟩ := hblocked v hhv
  -- Type II ({b, p}) gives a 9-cycle (d, a, x, e, p, v', h, u', b) with THREE deg-2 centers d, e, h,
  -- forcing G ≃g cycleGraph 9 -> deg f = 2, contradicting hdeg_f ≥ 3!
  have hno_bp_h : ∀ u' v', G.Adj h u' → G.Adj h v' → u' ≠ v' → G.Adj C.b u' → G.Adj C.p v' → False := by
    intro u' v' hu' hv' huv' hbu' hpv'
    let C' : NineCycleTwoLow G D :=
      { d := C.d, a := C.a, x := C.x, e := C.e, p := C.p, q := v', f := h, y := u', b := C.b
        hdD := C.hdD, heD := C.heD, hfD := hhD, hde := C.hde, hdf := hhd.symm, hef := hhe.symm
        hda := C.hda, hax := C.hax, hex := C.hex, hep := C.hep, hpq := hpv', hfq := hv',
        hfy := hu', hby := hbu', hdb := C.hdb, hab := C.hab, hxp := C.hxp, hqy := huv'.symm }
    have hiso := nine_cycle_three_deg_two_iso_cycleGraph9 hconn (hg.trans' (by decide))
      hdeg hwvc heff C' hdeg_d hdeg_e hdeg_h
    have hf2 := degree_eq_two_of_iso_cycleGraph9 hiso C.f
    omega
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsuT hsvT
  rcases hsuT with rfl | rfl | rfl | rfl <;> rcases hsvT with rfl | rfl | rfl | rfl
  · exact (huv (ab_uniq _ _ hhu hhv (Or.inl hsu) (Or.inl hsv))).elim
  · exact (huv (ab_uniq _ _ hhu hhv (Or.inl hsu) (Or.inr hsv))).elim
  · exact (hno_ap_h u v hhu hhv hsu hsv).elim
  · exact ⟨h, hhD, hhd, hhe, hhf, hdeg_h, u, v, hhu, hhv, huv, hsu, hsv.symm⟩
  · exact (huv (ab_uniq _ _ hhu hhv (Or.inr hsu) (Or.inl hsv))).elim
  · exact (huv (ab_uniq _ _ hhu hhv (Or.inr hsu) (Or.inr hsv))).elim
  · exact (hno_bp_h u v hhu hhv huv hsu hsv).elim
  · exact (hno_bt_h u v hhu hhv hsu hsv).elim
  · exact (hno_ap_h v u hhv hhu hsv hsu).elim
  · exact (hno_bp_h v u hhv hhu huv.symm hsv hsu).elim
  · exact (huv (p_uniq _ _ hhu hhv hsu hsv)).elim
  · exact (hno_pt_h u v hhu hhv hsu hsv).elim
  · exact ⟨h, hhD, hhd, hhe, hhf, hdeg_h, v, u, hhv, hhu, huv.symm, hsv, hsu.symm⟩
  · exact (hno_bt_h v u hhv hhu hsv hsu).elim
  · exact (hno_pt_h v u hhv hhu hsv hsu).elim
  · exact (huv (t_uniq _ _ hhu hhv hsu hsv)).elim

/-- Simultaneous exchange sublemma for Claim A: If `deg(d) = deg(e) = 2` and `deg(f) ≥ 3` on a
    9-cycle `(d, a, x, e, p, q, f, y, b)`, then `deg(y) = 2`! -/
lemma claimA_deg_y_eq_two [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (C : NineCycleTwoLow G D)
    (hdeg_d : G.degree C.d = 2) (hdeg_e : G.degree C.e = 2) (hdeg_f : 3 ≤ G.degree C.f) :
    G.degree C.y = 2 := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hCd : G.neighborFinset C.d = {C.a, C.b} :=
    neighborFinset_eq_pair_of_deg_two hdeg_d C.hda C.hdb C.hab
  have hCe : G.neighborFinset C.e = {C.x, C.p} :=
    neighborFinset_eq_pair_of_deg_two hdeg_e C.hex C.hep C.hxp
  let K : Finset V := (G.neighborFinset C.f).erase C.y
  -- For every t ∈ K, choose (h_t, u_t, v_t) (with h_q = e, u_q = x, v_q = p for t = q)
  have hex : ∀ t : V, ∃ tup : V × V × V, t ∈ K →
      tup.1 ∈ D ∧ tup.1 ≠ C.d ∧ tup.1 ≠ C.f ∧ G.degree tup.1 = 2 ∧
      G.Adj tup.1 tup.2.1 ∧ G.Adj tup.1 tup.2.2 ∧ tup.2.1 ≠ tup.2.2 ∧
      G.Adj C.a tup.2.1 ∧ G.Adj tup.2.2 t := by
    intro t
    by_cases htK : t ∈ K
    · have hty : t ≠ C.y := (Finset.mem_erase.mp htK).1
      have hft : G.Adj C.f t := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp htK).2
      by_cases htq : t = C.q
      · subst htq
        exact ⟨(C.e, C.x, C.p), fun _ =>
          ⟨C.heD, C.hde.symm, C.hef, hdeg_e, C.hex, C.hep, C.hxp, C.hax, C.hpq⟩⟩
      · obtain ⟨h, hhD, hhd, _, hhf, hdegh, u, v, hhu, hhv, huv, hau, hvt⟩ :=
          claimA_unique_blocked hconn hg hdeg hwvc heff C hdeg_d hdeg_e hdeg_f hft htq hty
        exact ⟨(h, u, v), fun _ => ⟨hhD, hhd, hhf, hdegh, hhu, hhv, huv, hau, hvt⟩⟩
    · exact ⟨(C.e, C.x, C.p), fun h => (htK h).elim⟩
  choose tup htup using hex
  let hf : V → V := fun t => (tup t).1
  let uf : V → V := fun t => (tup t).2.1
  let vf : V → V := fun t => (tup t).2.2
  -- hf is injective on K (by ≤ 1 edge between C_{hf t} and C_f!)
  have hf_inj : Set.InjOn hf K := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨hh₁, _, hhf₁, _, _, hhv₁, _, _, hvt₁⟩ := htup t₁ ht₁
    obtain ⟨_, _, _, _, _, hhv₂, _, _, hvt₂⟩ := htup t₂ ht₂
    have hft₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp ht₁).2
    have hft₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp ht₂).2
    have hhv₂' : G.Adj (hf t₁) (vf t₂) := by rw [heq]; exact hhv₂
    exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hh₁ C.hfD hhf₁
      hhv₁ hhv₂' hft₁ hft₂ hvt₁ hvt₂).2
  -- uf and vf are injective on K (since they lie in distinct blocks C_{hf t})
  have uf_inj : Set.InjOn uf K := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    obtain ⟨hh₁, _, _, _, hhu₁, _, _, _, _⟩ := htup t₁ ht₁
    obtain ⟨hh₂, _, _, _, hhu₂, _, _, _, _⟩ := htup t₂ ht₂
    exact efficientDom_closed_disjoint heff hh₁ hh₂ (fun h => hne (hf_inj ht₁ ht₂ h))
      (Or.inr hhu₁) (Or.inr hhu₂) heq
  have vf_inj : Set.InjOn vf K := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    obtain ⟨hh₁, _, _, _, _, hhv₁, _, _, _⟩ := htup t₁ ht₁
    obtain ⟨hh₂, _, _, _, _, hhv₂, _, _, _⟩ := htup t₂ ht₂
    exact efficientDom_closed_disjoint heff hh₁ hh₂ (fun h => hne (hf_inj ht₁ ht₂ h))
      (Or.inr hhv₁) (Or.inr hhv₂) heq
  -- Simultaneous exchange D'' = (D \ U) ∪ X
  let U : Finset V := insert C.d (insert C.f (K.image hf))
  let X : Finset V := insert C.a (insert C.y (K.image vf))
  let D'' : Finset V := (D \ U) ∪ X
  have hUsub : U ⊆ D := by
    intro w hw
    simp only [U, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨t, htK, rfl⟩
    · exact C.hdD
    · exact C.hfD
    · exact (htup t htK).1
  have hdisj_UX : Disjoint (D \ U) X := by
    rw [Finset.disjoint_left]
    intro w hw hwX
    have hwD := (Finset.mem_sdiff.mp hw).1
    simp only [X, Finset.mem_insert, Finset.mem_image] at hwX
    rcases hwX with rfl | rfl | ⟨t, htK, rfl⟩
    · exact heff.1 C.d C.hdD C.a hwD C.hda
    · exact heff.1 C.f C.hfD C.y hwD C.hfy
    · exact heff.1 (hf t) (htup t htK).1 (vf t) hwD (htup t htK).2.2.2.2.2.1
  -- Independence of X
  have hXind : IsIndep G X := by
    have hno_ay : ¬G.Adj C.a C.y := fun h => C.hab
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD C.hfD C.hdf
        C.hda C.hdb C.hfy C.hfy h C.hby).1
    have hno_av : ∀ t ∈ K, ¬G.Adj C.a (vf t) := by
      intro t htK hadj
      obtain ⟨hh, hhd, _, _, hhu, hhv, huv, hau, _⟩ := htup t htK
      exact huv (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hdD hh hhd.symm
        C.hda C.hda hhu hhv hau hadj).2
    have hno_yv : ∀ t ∈ K, ¬G.Adj C.y (vf t) := by
      intro t htK hadj
      obtain ⟨hh, _, hhf, _, _, hhv, _, _, hvt⟩ := htup t htK
      have hty := (Finset.mem_erase.mp htK).1
      have hft := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp htK).2
      exact hty.symm (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff C.hfD hh hhf.symm
        C.hfy hft hhv hhv hadj hvt.symm).1
    have hno_vv : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → ¬G.Adj (vf t₁) (vf t₂) := by
      intro t₁ ht₁ t₂ ht₂ hne hadj
      obtain ⟨hh₁, hhd₁, _, _, hhu₁, hhv₁, huv₁, hau₁, _⟩ := htup t₁ ht₁
      obtain ⟨hh₂, hhd₂, _, _, hhu₂, hhv₂, huv₂, hau₂, _⟩ := htup t₂ ht₂
      have hh12 : hf t₁ ≠ hf t₂ := fun h => hne (hf_inj ht₁ ht₂ h)
      have hd_1 := fun x y hx hy => efficientDom_closed_disjoint heff C.hdD hh₁ hhd₁.symm (x := x) (y := y) hx hy
      have hd_2 := fun x y hx hy => efficientDom_closed_disjoint heff C.hdD hh₂ hhd₂.symm (x := x) (y := y) hx hy
      have h1_2 := fun x y hx hy => efficientDom_closed_disjoint heff hh₁ hh₂ hh12 (x := x) (y := y) hx hy
      -- 7-cycle vf t₁ - hf t₁ - uf t₁ - a - uf t₂ - hf t₂ - vf t₂ - vf t₁
      refine no_cycle7 hg hhv₁.symm hhu₁ hau₁.symm hau₂ hhu₂.symm hhv₂ hadj.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hhv₁.symm.ne, huv₁.symm, (hd_1 C.a (vf t₁) (Or.inr C.hda) (Or.inr hhv₁)).symm,
          h1_2 (vf t₁) (uf t₂) (Or.inr hhv₁) (Or.inr hhu₂),
          h1_2 (vf t₁) (hf t₂) (Or.inr hhv₁) (Or.inl rfl),
          h1_2 (vf t₁) (vf t₂) (Or.inr hhv₁) (Or.inr hhv₂)⟩,
        ⟨hhu₁.ne, (hd_1 C.a (hf t₁) (Or.inr C.hda) (Or.inl rfl)).symm,
          h1_2 (hf t₁) (uf t₂) (Or.inl rfl) (Or.inr hhu₂), hh12,
          h1_2 (hf t₁) (vf t₂) (Or.inl rfl) (Or.inr hhv₂)⟩,
        ⟨(hd_1 C.a (uf t₁) (Or.inr C.hda) (Or.inr hhu₁)).symm,
          h1_2 (uf t₁) (uf t₂) (Or.inr hhu₁) (Or.inr hhu₂),
          h1_2 (uf t₁) (hf t₂) (Or.inr hhu₁) (Or.inl rfl),
          h1_2 (uf t₁) (vf t₂) (Or.inr hhu₁) (Or.inr hhv₂)⟩,
        ⟨hd_2 C.a (uf t₂) (Or.inr C.hda) (Or.inr hhu₂),
          hd_2 C.a (hf t₂) (Or.inr C.hda) (Or.inl rfl),
          hd_2 C.a (vf t₂) (Or.inr C.hda) (Or.inr hhv₂)⟩,
        ⟨hhu₂.symm.ne, huv₂⟩, hhv₂.ne⟩
    intro w₁ hw₁ w₂ hw₂ hadj
    simp only [X, Finset.mem_insert, Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | ⟨t₁, ht₁, rfl⟩ <;> rcases hw₂ with rfl | rfl | ⟨t₂, ht₂, rfl⟩
    · exact G.ne_of_adj hadj rfl
    · exact hno_ay hadj
    · exact hno_av t₂ ht₂ hadj
    · exact hno_ay hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hno_yv t₂ ht₂ hadj
    · exact hno_av t₁ ht₁ hadj.symm
    · exact hno_yv t₁ ht₁ hadj.symm
    · by_cases h12 : t₁ = t₂
      · subst h12; exact G.ne_of_adj hadj rfl
      · exact hno_vv t₁ ht₁ t₂ ht₂ h12 hadj
  have hD''ind : IsIndep G D'' := by
    intro w₁ hw₁ w₂ hw₂ hadj
    rcases Finset.mem_union.mp hw₁ with h1 | h1 <;> rcases Finset.mem_union.mp hw₂ with h2 | h2
    · exact heff.1 w₁ (Finset.mem_sdiff.mp h1).1 w₂ (Finset.mem_sdiff.mp h2).1 hadj
    · have h1D := (Finset.mem_sdiff.mp h1).1
      have h1U := (Finset.mem_sdiff.mp h1).2
      simp only [U, Finset.mem_insert, Finset.mem_image, not_or] at h1U
      simp only [X, Finset.mem_insert, Finset.mem_image] at h2
      rcases h2 with rfl | rfl | ⟨t, htK, rfl⟩
      · exact efficientDom_closed_disjoint heff h1D C.hdD h1U.1 (Or.inr hadj) (Or.inr C.hda) rfl
      · exact efficientDom_closed_disjoint heff h1D C.hfD h1U.2.1 (Or.inr hadj) (Or.inr C.hfy) rfl
      · exact efficientDom_closed_disjoint heff h1D (htup t htK).1
          (fun h => h1U.2.2 ⟨t, htK, h.symm⟩) (Or.inr hadj) (Or.inr (htup t htK).2.2.2.2.2.1) rfl
    · have h2D := (Finset.mem_sdiff.mp h2).1
      have h2U := (Finset.mem_sdiff.mp h2).2
      simp only [U, Finset.mem_insert, Finset.mem_image, not_or] at h2U
      simp only [X, Finset.mem_insert, Finset.mem_image] at h1
      rcases h1 with rfl | rfl | ⟨t, htK, rfl⟩
      · exact efficientDom_closed_disjoint heff h2D C.hdD h2U.1 (Or.inr hadj.symm) (Or.inr C.hda) rfl
      · exact efficientDom_closed_disjoint heff h2D C.hfD h2U.2.1 (Or.inr hadj.symm) (Or.inr C.hfy) rfl
      · exact efficientDom_closed_disjoint heff h2D (htup t htK).1
          (fun h => h2U.2.2 ⟨t, htK, h.symm⟩) (Or.inr hadj.symm) (Or.inr (htup t htK).2.2.2.2.2.1) rfl
    · exact hXind w₁ h1 w₂ h2 hadj
  -- D'' dominates every vertex of V!
  have hD''dom : IsDominating G D'' := by
    intro w
    obtain ⟨h, hhD, hw_or, _⟩ := efficientDom_exists_center heff w
    by_cases hhU : h ∈ U
    · apply isDominatedBy_mono Finset.subset_union_right
      simp only [U, Finset.mem_insert, Finset.mem_image] at hhU
      rcases hhU with rfl | rfl | ⟨t, htK, rfl⟩
      · rcases hw_or with rfl | hadj
        · exact Or.inr ⟨C.a, by simp [X], C.hda.symm⟩
        · have hm : w ∈ G.neighborFinset C.d := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
          rw [hCd] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Or.inl (by simp [X])
          · exact Or.inr ⟨C.y, by simp [X], C.hby.symm⟩
      · rcases hw_or with rfl | hadj
        · exact Or.inr ⟨C.y, by simp [X], C.hfy.symm⟩
        · by_cases hwy : w = C.y
          · subst hwy; exact Or.inl (by simp [X])
          · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwy, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩
            exact Or.inr ⟨vf w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem vf hwK)), (htup w hwK).2.2.2.2.2.2.2.2⟩
      · obtain ⟨_, _, _, hdegh, hhu, hhv, huv, hau, _⟩ := htup t htK
        rcases hw_or with rfl | hadj
        · exact Or.inr ⟨vf t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem vf htK)), hhv.symm⟩
        · have hCh : G.neighborFinset (hf t) = {uf t, vf t} :=
            neighborFinset_eq_pair_of_deg_two hdegh hhu hhv huv
          have hm : w ∈ G.neighborFinset (hf t) := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
          rw [hCh] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Or.inr ⟨C.a, by simp [X], hau⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem vf htK)))
    · have hhD'' : h ∈ D'' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
      rcases hw_or with rfl | hadj
      · exact Or.inl hhD''
      · exact Or.inr ⟨h, hhD'', hadj⟩
  -- Compute |U| = K.card + 2 and |X| = K.card + 2
  have hd_not_im : C.d ∉ K.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨t, htK, heq⟩; exact (htup t htK).2.1 heq
  have hf_not_im : C.f ∉ K.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨t, htK, heq⟩; exact (htup t htK).2.2.1 heq
  have hUcard : U.card = K.card + 2 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [C.hdf, hd_not_im]),
      Finset.card_insert_of_notMem hf_not_im, Finset.card_image_of_injOn hf_inj]
  have ha_not_im : C.a ∉ K.image vf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨t, htK, heq⟩
    exact efficientDom_closed_disjoint heff C.hdD (htup t htK).1 (htup t htK).2.1.symm
      (Or.inr C.hda) (Or.inr (htup t htK).2.2.2.2.2.1) heq.symm
  have hy_not_im : C.y ∉ K.image vf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨t, htK, heq⟩
    exact efficientDom_closed_disjoint heff C.hfD (htup t htK).1 (htup t htK).2.2.1.symm
      (Or.inr C.hfy) (Or.inr (htup t htK).2.2.2.2.2.1) heq.symm
  have hay : C.a ≠ C.y :=
    efficientDom_closed_disjoint heff C.hdD C.hfD C.hdf (Or.inr C.hda) (Or.inr C.hfy)
  have hXcard : X.card = K.card + 2 := by
    simp only [X]
    rw [Finset.card_insert_of_notMem (by simp [hay, ha_not_im]),
      Finset.card_insert_of_notMem hy_not_im, Finset.card_image_of_injOn vf_inj]
  have hD''card : D''.card = D.card := by
    rw [Finset.card_union_of_disjoint hdisj_UX, Finset.card_sdiff_of_subset hUsub, hUcard, hXcard]
    have hle : K.card + 2 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  -- Thus D'' is efficient! Apply degree-sum identity!
  have hD''eff : IsEfficientDom G D'' :=
    indep_dom_isEfficientDom (hg.trans' (by decide)) hwvc hDmin hD''ind hD''dom hD''card
  have hsum := efficientDom_degree_sum_eq heff hD''eff hD''card.symm
  have hdiff1 : D \ D'' = U := by
    ext w; simp only [D'', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hwD, hnot⟩; by_contra hwU; exact hnot (Or.inl ⟨hwD, hwU⟩)
    · intro hwU; refine ⟨hUsub hwU, ?_⟩
      rintro (⟨_, hwU'⟩ | hwX)
      · exact hwU' hwU
      · simp only [X, Finset.mem_insert, Finset.mem_image] at hwX
        rcases hwX with rfl | rfl | ⟨t, htK, rfl⟩
        · exact heff.1 C.d C.hdD C.a (hUsub hwU) C.hda
        · exact heff.1 C.f C.hfD C.y (hUsub hwU) C.hfy
        · exact heff.1 (hf t) (htup t htK).1 (vf t) (hUsub hwU) (htup t htK).2.2.2.2.2.1
  have hdiff2 : D'' \ D = X := by
    ext w; simp only [D'', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨hwD, _⟩ | hwX, hwD'⟩; exact (hwD' hwD).elim; exact hwX
    · intro hwX; refine ⟨Or.inr hwX, fun hwD => ?_⟩
      simp only [X, Finset.mem_insert, Finset.mem_image] at hwX
      rcases hwX with rfl | rfl | ⟨t, htK, rfl⟩
      · exact heff.1 C.d C.hdD C.a hwD C.hda
      · exact heff.1 C.f C.hfD C.y hwD C.hfy
      · exact heff.1 (hf t) (htup t htK).1 (vf t) hwD (htup t htK).2.2.2.2.2.1
  rw [hdiff1, hdiff2] at hsum
  -- Compute ∑_{v ∈ U} deg v = 2 + deg f + 2 * K.card
  have hKcard : K.card + 1 = G.degree C.f := by
    simp only [K, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr C.hfy),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hsumU : ∑ w ∈ U, G.degree w = 2 + G.degree C.f + 2 * K.card := by
    simp only [U]
    rw [Finset.sum_insert (by simp [C.hdf, hd_not_im]), Finset.sum_insert hf_not_im,
      Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => hf_inj ht₁ ht₂ h), hdeg_d]
    have h2 : ∑ t ∈ K, G.degree (hf t) = ∑ _t ∈ K, 2 :=
      Finset.sum_congr rfl fun t htK => (htup t htK).2.2.2.1
    rw [h2, Finset.sum_const, smul_eq_mul]
    omega
  -- Lower bound deg a ≥ 1 + K.card (d and all u_t for t ∈ K are distinct neighbors of a!)
  have hdega_ge : G.degree C.f ≤ G.degree C.a := by
    have hsub : insert C.d (K.image uf) ⊆ G.neighborFinset C.a := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨t, htK, rfl⟩
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr C.hda.symm
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (htup t htK).2.2.2.2.2.2.2.1
    have hd_not_uf : C.d ∉ K.image uf := by
      rintro hm; rcases Finset.mem_image.mp hm with ⟨t, htK, heq⟩
      exact efficientDom_closed_disjoint heff C.hdD (htup t htK).1 (htup t htK).2.1.symm
        (Or.inl rfl) (Or.inr (htup t htK).2.2.2.2.1) heq.symm
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hd_not_uf,
      Finset.card_image_of_injOn uf_inj] at hle
    omega
  have hsumX : G.degree C.a + G.degree C.y + 2 * K.card ≤ ∑ w ∈ X, G.degree w := by
    simp only [X]
    rw [Finset.sum_insert (by simp [hay, ha_not_im]), Finset.sum_insert hy_not_im,
      Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => vf_inj ht₁ ht₂ h)]
    have hle : ∑ _t ∈ K, 2 ≤ ∑ t ∈ K, G.degree (vf t) :=
      Finset.sum_le_sum fun t _ => hdeg (vf t)
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  have hdy := hdeg C.y
  omega

/-- Claim A (Extension of Lemma 4.3 to girth ≥ 8): Any 9-cycle `(d, a, x, e, p, q, f, y, b)`
    through three distinct centers `d, e, f ∈ D` with `deg(d) = deg(e) = 2` forces
    `G ≃g SimpleGraph.cycleGraph 9`. -/
theorem nine_cycle_two_deg_two_iso_cycleGraph9 [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (C : NineCycleTwoLow G D)
    (hdeg_d : G.degree C.d = 2) (hdeg_e : G.degree C.e = 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 9) := by
  classical
  by_cases hdeg_f2 : G.degree C.f = 2
  · exact nine_cycle_three_deg_two_iso_cycleGraph9 hconn (hg.trans' (by decide))
      hdeg hwvc heff C hdeg_d hdeg_e hdeg_f2
  · exfalso
    have hdeg_f : 3 ≤ G.degree C.f := by have := hdeg C.f; omega
    -- Pick t ∈ C_f \ {q, y}
    have hCf_rem : (((G.neighborFinset C.f).erase C.y).erase C.q).Nonempty := by
      rw [← Finset.card_pos]
      have hq_in : C.q ∈ (G.neighborFinset C.f).erase C.y :=
        Finset.mem_erase.mpr ⟨C.hqy, (SimpleGraph.mem_neighborFinset G _ _).mpr C.hfq⟩
      rw [Finset.card_erase_of_mem hq_in,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr C.hfy),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨t, ht_mem⟩ := hCf_rem
    have htq : t ≠ C.q := (Finset.mem_erase.mp ht_mem).1
    have hty : t ≠ C.y := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
    have hft : G.Adj C.f t :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).2
    -- Get blocked deg-2 center h_t with C_{h_t} = {u_t, v_t}, a ~ u_t, v_t ~ t
    obtain ⟨ht, hhtD, hhtd, hhte, hhtf, hdeg_ht, ut, vt, hht_ut, hht_vt, hut_vt, haut, hvtt⟩ :=
      claimA_unique_blocked hconn hg hdeg hwvc heff C hdeg_d hdeg_e hdeg_f hft htq hty
    -- 1) Apply claimA_deg_y_eq_two to 9-cycle (ht, ut, a, d, b, y, f, t, vt) -> deg t = 2!
    let C1 : NineCycleTwoLow G D :=
      { d := ht, a := ut, x := C.a, e := C.d, p := C.b, q := C.y, f := C.f, y := t, b := vt
        hdD := hhtD, heD := C.hdD, hfD := C.hfD, hde := hhtd, hdf := hhtf, hef := C.hdf
        hda := hht_ut, hax := haut.symm, hex := C.hda, hep := C.hdb, hpq := C.hby,
        hfq := C.hfy, hfy := hft, hby := hvtt, hdb := hht_vt,
        hab := hut_vt, hxp := C.hab, hqy := hty.symm }
    have hdeg_t : G.degree t = 2 :=
      claimA_deg_y_eq_two hconn hg hdeg hwvc heff C1 hdeg_ht hdeg_d hdeg_f
    -- 2) Apply claimA_unique_blocked to 9-cycle (e, x, a, d, b, y, f, q, p) with x playing a!
    let C2 : NineCycleTwoLow G D :=
      { d := C.e, a := C.x, x := C.a, e := C.d, p := C.b, q := C.y, f := C.f, y := C.q, b := C.p
        hdD := C.heD, heD := C.hdD, hfD := C.hfD, hde := C.hde.symm, hdf := C.hef, hef := C.hdf
        hda := C.hex, hax := C.hax.symm, hex := C.hda, hep := C.hdb, hpq := C.hby,
        hfq := C.hfy, hfy := C.hfq, hby := C.hpq, hdb := C.hep,
        hab := C.hxp, hxp := C.hab, hqy := C.hqy.symm }
    obtain ⟨h', hh'D, _, _, hh'f, _, u', v', hh'u', hh'v', hu'v', hxu', hv't⟩ :=
      claimA_unique_blocked hconn hg hdeg hwvc heff C2 hdeg_e hdeg_d hdeg_f hft hty htq
    -- 3) Since deg(t) = 2 and N(t) = {f, vt}, we must have v' = vt!
    have hf_ne_vt : C.f ≠ vt :=
      efficientDom_closed_disjoint heff C.hfD hhtD hhtf.symm (Or.inl rfl) (Or.inr hht_vt)
    have hNt : G.neighborFinset t = {C.f, vt} :=
      neighborFinset_eq_pair_of_deg_two hdeg_t hft.symm hvtt.symm hf_ne_vt
    have hv'mem : v' ∈ G.neighborFinset t := (SimpleGraph.mem_neighborFinset G _ _).mpr hv't.symm
    rw [hNt] at hv'mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'mem
    have hv'_eq : v' = vt := hv'mem.resolve_left fun h =>
      efficientDom_closed_disjoint heff hh'D C.hfD hh'f (Or.inr hh'v') (Or.inl rfl) h
    -- 4) Since v' = vt lies in both C_{h'} and C_{ht}, uniqueness of center gives h' = ht!
    have hh'_eq : h' = ht := by
      by_contra hne
      exact efficientDom_closed_disjoint heff hh'D hhtD hne (Or.inr hh'v') (Or.inr hht_vt) hv'_eq
    -- 5) Since deg(ht) = 2 and u' ≠ v' = vt, we must have u' = ut!
    have hNht : G.neighborFinset ht = {ut, vt} :=
      neighborFinset_eq_pair_of_deg_two hdeg_ht hht_ut hht_vt hut_vt
    have hu'mem : u' ∈ G.neighborFinset ht := (SimpleGraph.mem_neighborFinset G _ _).mpr (hh'_eq ▸ hh'u')
    rw [hNht] at hu'mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'mem
    have hu'_eq : u' = ut := hu'mem.resolve_right (fun h => hu'v' (h.trans hv'_eq.symm))
    -- 6) Triangle a - x - ut - a!
    exact no_cycle3 (hg.trans' (by decide)) C.hax (hu'_eq ▸ hxu') haut.symm

end ClaimA

section MainGirthEight

variable {G : SimpleGraph V}

/-- Claim B (Three-center exchange at a degree-2 center `r ∈ D` at girth ≥ 8):
    Assuming `¬Nonempty (G ≃g cycleGraph 9)`, for every valid pair `(z, w) ∈ (C_e \ {x}) × (C_f \ {y})`
    with `¬G.Adj z w` covering any `C_e--C_f` edge, there exists a degree-2 center `h ∈ D \ {r, e, f}`
    with `C_h = {u, v}` and `G.Adj z u`, `G.Adj v w`. -/
lemma three_center_exchange_g8 [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    (hnotC9 : ¬Nonempty (G ≃g SimpleGraph.cycleGraph 9))
    {D : Finset V} (heff : IsEfficientDom G D)
    {r b c x y e f z w : V}
    (hrD : r ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (hdeg_r : G.degree r = 2) (hrb : G.Adj r b) (hrc : G.Adj r c) (hbc : b ≠ c)
    (hbx : G.Adj b x) (hex : G.Adj e x) (hcy : G.Adj c y) (hfy : G.Adj f y)
    (hez : G.Adj e z) (hzx : z ≠ x) (hfw : G.Adj f w) (hwy : w ≠ y)
    (hzw_not : ¬G.Adj z w)
    (hcov_ef : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = z ∨ v = w) :
    ∃ h ∈ D, h ≠ r ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 2 ∧
      ∃ u v, G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj z u ∧ G.Adj v w := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hCr : G.neighborFinset r = {b, c} :=
    neighborFinset_eq_pair_of_deg_two hdeg_r hrb hrc hbc
  have hr_e : ∀ u v, (u = r ∨ G.Adj r u) → (v = e ∨ G.Adj e v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hrD heD hre hu hv
  have hr_f : ∀ u v, (u = r ∨ G.Adj r u) → (v = f ∨ G.Adj f v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hrD hfD hrf hu hv
  have he_f : ∀ u v, (u = e ∨ G.Adj e u) → (v = f ∨ G.Adj f v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff heD hfD hef hu hv
  let U : Finset V := {r, e, f}
  let T : Finset V := {b, c, z, w}
  let S : Finset V := (D \ U) ∪ T
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact hrD; exact heD; exact hfD
  have hUcard : U.card = 3 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [hre, hrf]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  have hTind : IsIndep G T := by
    have hno_bc := efficientDom_block_indep (hg.trans' (by decide)) heff hrb hrc
    have hno_bz : ¬G.Adj b z := fun h => hzx
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD heD hre hrb hrb hez hex h hbx).2
    have hno_bw : ¬G.Adj b w := fun h => hbc
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hfD hrf hrb hrc hfw hfy h hcy).1
    have hno_cz : ¬G.Adj c z := fun h => hbc
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD heD hre hrb hrc hex hez hbx h).1
    have hno_cw : ¬G.Adj c w := fun h => hwy
      (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hfD hrf hrc hrc hfw hfy h hcy).2
    intro u hu v hv huv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.ne_of_adj huv rfl
      | exact hno_bc huv | exact hno_bc huv.symm
      | exact hno_bz huv | exact hno_bz huv.symm
      | exact hno_bw huv | exact hno_bw huv.symm
      | exact hno_cz huv | exact hno_cz huv.symm
      | exact hno_cw huv | exact hno_cw huv.symm
      | exact hzw_not huv | exact hzw_not huv.symm
  have hno_DT : ∀ h ∈ D \ U, ∀ s ∈ T, ¬G.Adj h s := by
    intro h hh s hs hadj
    have hhD := (Finset.mem_sdiff.mp hh).1
    have hhU := (Finset.mem_sdiff.mp hh).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact efficientDom_closed_disjoint heff hhD hrD hhU.1 (Or.inr hadj) (Or.inr hrb) rfl
    · exact efficientDom_closed_disjoint heff hhD hrD hhU.1 (Or.inr hadj) (Or.inr hrc) rfl
    · exact efficientDom_closed_disjoint heff hhD heD hhU.2.1 (Or.inr hadj) (Or.inr hez) rfl
    · exact efficientDom_closed_disjoint heff hhD hfD hhU.2.2 (Or.inr hadj) (Or.inr hfw) rfl
  have hdisj_DT : Disjoint (D \ U) T := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    have hvD := (Finset.mem_sdiff.mp hv).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | rfl | rfl | rfl
    · exact heff.1 r hrD v hvD hrb
    · exact heff.1 r hrD v hvD hrc
    · exact heff.1 e heD v hvD hez
    · exact heff.1 f hfD v hvD hfw
  have hSind : IsIndep G S := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huD | huT <;> rcases Finset.mem_union.mp hv with hvD | hvT
    · exact heff.1 u (Finset.mem_sdiff.mp huD).1 v (Finset.mem_sdiff.mp hvD).1 huv
    · exact hno_DT u huD v hvT huv
    · exact hno_DT v hvD u huT huv.symm
    · exact hTind u huT v hvT huv
  have hSve : IsVEDominating G S := by
    rw [isVEDominating_iff_indep_undom]
    intro u v hu hv huv
    have hloc : ∀ q, ¬IsDominatedBy G S q →
        (G.Adj e q ∧ q ≠ x ∧ q ≠ z) ∨ (G.Adj f q ∧ q ≠ y ∧ q ≠ w) := by
      intro q hq
      obtain ⟨h, hhD, hq_or, _⟩ := efficientDom_exists_center heff q
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hhU
        rcases hhU with hhr' | hhe' | hhf'
        · rw [hhr'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [T]), hrb.symm⟩)).elim
          · have hm : q ∈ G.neighborFinset r := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
            rw [hCr] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> exact (hq (Or.inl (Finset.mem_union_right _ (by simp [T])))).elim
        · rw [hhe'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨z, Finset.mem_union_right _ (by simp [T]), hez.symm⟩)).elim
          · exact Or.inl ⟨hadj,
              fun h' => hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [T]), h' ▸ hbx⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩
        · rw [hhf'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨w, Finset.mem_union_right _ (by simp [T]), hfw.symm⟩)).elim
          · exact Or.inr ⟨hadj,
              fun h' => hq (Or.inr ⟨c, Finset.mem_union_right _ (by simp [T]), h' ▸ hcy⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩
      · exfalso
        have hhS : h ∈ S := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hq_or with rfl | hadj
        · exact hq (Or.inl hhS)
        · exact hq (Or.inr ⟨h, hhS, hadj⟩)
    rcases hloc u hu with ⟨heu, _, huz⟩ | ⟨hfu, _, huw⟩ <;>
      rcases hloc v hv with ⟨hev, _, hvz⟩ | ⟨hfv, _, hvw⟩
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff heu hev huv
    · rcases hcov_ef u v heu hfv huv with rfl | rfl; exact huz rfl; exact hvw rfl
    · rcases hcov_ef v u hev hfu huv.symm with rfl | rfl; exact hvz rfl; exact huw rfl
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hfu hfv huv
  -- Every s ∈ T has a private neighbor in S (x, y, e, f)
  have hT_priv : ∀ s ∈ T, (privNbrs G S s).Nonempty := by
    intro s hsT
    have hs : s ∈ S := Finset.mem_union_right _ hsT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
    rcases hsT with h1 | h1 | h1 | h1
    · subst s
      refine ⟨x, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hbx, ?_⟩⟩
      rintro (hx_in | ⟨d', hd', hd'x⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hx_in) with hxD | hxT
        · exact heff.1 e heD x (Finset.mem_sdiff.mp hxD).1 hex
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with h2 | h2 | h2 | h2
          · exact hbx.ne h2.symm
          · exact hr_e c x (Or.inr hrc) (Or.inr hex) h2.symm
          · exact hzx h2.symm
          · exact he_f x w (Or.inr hex) (Or.inr hfw) h2
      · have hd'ne : d' ≠ b := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · have hd'e : d' ≠ e := fun h => (Finset.mem_sdiff.mp hd'D).2 (by simp [U, h])
          exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 heD hd'e
            (Or.inr hd'x) (Or.inr hex) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · exact hd'ne h2
          · subst d'; exact hbc (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              hrD heD hre hrb hrc hex hex hbx hd'x).1
          · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff hez hex hd'x
          · subst d'
            refine no_cycle7 hg hrb hbx hd'x.symm hfw.symm hfy hcy.symm hrc.symm ?_
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hrb.ne, hr_e r x (Or.inl rfl) (Or.inr hex), hr_f r w (Or.inl rfl) (Or.inr hfw),
                hrf, hr_f r y (Or.inl rfl) (Or.inr hfy), hrc.ne⟩,
              ⟨hr_e b x (Or.inr hrb) (Or.inr hex), hr_f b w (Or.inr hrb) (Or.inr hfw),
                hr_f b f (Or.inr hrb) (Or.inl rfl), hr_f b y (Or.inr hrb) (Or.inr hfy), hbc⟩,
              ⟨he_f x w (Or.inr hex) (Or.inr hfw), he_f x f (Or.inr hex) (Or.inl rfl),
                he_f x y (Or.inr hex) (Or.inr hfy), (hr_e c x (Or.inr hrc) (Or.inr hex)).symm⟩,
              ⟨hfw.symm.ne, hwy, (hr_f c w (Or.inr hrc) (Or.inr hfw)).symm⟩,
              ⟨hfy.ne, (hr_f c f (Or.inr hrc) (Or.inl rfl)).symm⟩,
              (hr_f c y (Or.inr hrc) (Or.inr hfy)).symm⟩
    · subst s
      refine ⟨y, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hcy, ?_⟩⟩
      rintro (hy_in | ⟨d', hd', hd'y⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hy_in) with hyD | hyT
        · exact heff.1 f hfD y (Finset.mem_sdiff.mp hyD).1 hfy
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with h2 | h2 | h2 | h2
          · exact hr_f b y (Or.inr hrb) (Or.inr hfy) h2.symm
          · exact hcy.ne h2.symm
          · exact he_f z y (Or.inr hez) (Or.inr hfy) h2.symm
          · exact hwy h2.symm
      · have hd'ne : d' ≠ c := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · have hd'f : d' ≠ f := fun h => (Finset.mem_sdiff.mp hd'D).2 (by simp [U, h])
          exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 hfD hd'f
            (Or.inr hd'y) (Or.inr hfy) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact hbc (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff
              hrD hfD hrf hrb hrc hfy hfy hd'y hcy).1
          · exact hd'ne h2
          · subst d'
            refine no_cycle7 hg hrc hcy hd'y.symm hez.symm hex hbx.symm hrb.symm ?_
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hrc.ne, hr_f r y (Or.inl rfl) (Or.inr hfy), hr_e r z (Or.inl rfl) (Or.inr hez),
                hre, hr_e r x (Or.inl rfl) (Or.inr hex), hrb.ne⟩,
              ⟨hr_f c y (Or.inr hrc) (Or.inr hfy), hr_e c z (Or.inr hrc) (Or.inr hez),
                hr_e c e (Or.inr hrc) (Or.inl rfl), hr_e c x (Or.inr hrc) (Or.inr hex), hbc.symm⟩,
              ⟨(he_f z y (Or.inr hez) (Or.inr hfy)).symm, (he_f e y (Or.inl rfl) (Or.inr hfy)).symm,
                (he_f x y (Or.inr hex) (Or.inr hfy)).symm, (hr_f b y (Or.inr hrb) (Or.inr hfy)).symm⟩,
              ⟨hez.symm.ne, hzx, (hr_e b z (Or.inr hrb) (Or.inr hez)).symm⟩,
              ⟨hex.ne, (hr_e b e (Or.inr hrb) (Or.inl rfl)).symm⟩,
              (hr_e b x (Or.inr hrb) (Or.inr hex)).symm⟩
          · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff hfw hfy hd'y
    · subst s
      refine ⟨e, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hez.symm, ?_⟩⟩
      rintro (he_in | ⟨d', hd', hd'e⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase he_in) with heD | heT
        · exact (Finset.mem_sdiff.mp heD).2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with h2 | h2 | h2 | h2
          · exact hr_e b e (Or.inr hrb) (Or.inl rfl) h2.symm
          · exact hr_e c e (Or.inr hrc) (Or.inl rfl) h2.symm
          · exact hez.ne h2
          · exact he_f e w (Or.inl rfl) (Or.inr hfw) h2
      · have hd'ne : d' ≠ z := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 e heD hd'e
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact hr_e b b (Or.inr hrb) (Or.inr hd'e.symm) rfl
          · subst d'; exact hr_e c c (Or.inr hrc) (Or.inr hd'e.symm) rfl
          · exact hd'ne h2
          · subst d'; exact he_f w w (Or.inr hd'e.symm) (Or.inr hfw) rfl
    · subst s
      refine ⟨f, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hfw.symm, ?_⟩⟩
      rintro (hf_in | ⟨d', hd', hd'f⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hf_in) with hfD | hfT
        · exact (Finset.mem_sdiff.mp hfD).2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hfT
          rcases hfT with h2 | h2 | h2 | h2
          · exact hr_f b f (Or.inr hrb) (Or.inl rfl) h2.symm
          · exact hr_f c f (Or.inr hrc) (Or.inl rfl) h2.symm
          · exact he_f z f (Or.inr hez) (Or.inl rfl) h2.symm
          · exact hfw.ne h2
      · have hd'ne : d' ≠ w := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 f hfD hd'f
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h2 | h2 | h2 | h2
          · subst d'; exact hr_f b b (Or.inr hrb) (Or.inr hd'f.symm) rfl
          · subst d'; exact hr_f c c (Or.inr hrc) (Or.inr hd'f.symm) rfl
          · subst d'; exact he_f z z (Or.inr hez) (Or.inr hd'f.symm) rfl
          · exact hd'ne h2
  -- Since |S| = |D| + 1, some h ∈ D \ U must be blocked by T!
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by
          simp [hbc, hr_e b z (Or.inr hrb) (Or.inr hez), hr_f b w (Or.inr hrb) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by
          simp [hr_e c z (Or.inr hrc) (Or.inr hez), hr_f c w (Or.inr hrc) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by simp [he_f z w (Or.inr hez) (Or.inr hfw)]),
      Finset.card_singleton]
  have hScard : S.card = D.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_DT, Finset.card_sdiff_of_subset hUsub, hUcard, hTcard]
    have h3 : 3 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  have hex_blocked : ∃ h ∈ D \ U, ∀ u, G.Adj h u → ∃ s ∈ T, G.Adj s u := by
    by_contra hno
    push Not at hno
    have hSmin : IsMinIndepVEDom G S := by
      rw [isMinIndepVEDom_iff_privNbrs ⟨hSind, hSve⟩]
      intro s hs
      rcases Finset.mem_union.mp hs with hsD | hsT
      · obtain ⟨u, hsu, hnoT⟩ := hno s hsD
        refine ⟨u, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hsu, ?_⟩⟩
        rintro (hu_in | ⟨d', hd', hd'u⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hu_in) with huD | huT
          · exact heff.1 s (Finset.mem_sdiff.mp hsD).1 u (Finset.mem_sdiff.mp huD).1 hsu
          · exact hno_DT s hsD u huT hsu
        · have hd'ne : d' ≠ s := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
          · exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hsD).1
              (Finset.mem_sdiff.mp hd'D).1 hd'ne.symm (Or.inr hsu) (Or.inr hd'u) rfl
          · exact hnoT d' hd'T hd'u
      · exact hT_priv s hsT
    have heq := hwvc D S hDmin hSmin
    omega
  obtain ⟨h, hh_sd, hblocked⟩ := hex_blocked
  have hhD : h ∈ D := (Finset.mem_sdiff.mp hh_sd).1
  have hhU := (Finset.mem_sdiff.mp hh_sd).2
  simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
  have hhr : h ≠ r := hhU.1
  have hhe : h ≠ e := hhU.2.1
  have hhf : h ≠ f := hhU.2.2
  have hr_h : ∀ u v, (u = r ∨ G.Adj r u) → (v = h ∨ G.Adj h v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hrD hhD hhr.symm hu hv
  have he_h : ∀ u v, (u = e ∨ G.Adj e u) → (v = h ∨ G.Adj h v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff heD hhD hhe.symm hu hv
  have hf_h : ∀ u v, (u = f ∨ G.Adj f u) → (v = h ∨ G.Adj h v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hfD hhD hhf.symm hu hv
  -- Forbidden pairs: {b, z} and {c, w} (5- or 7-cycles!)
  have hno_bz_h : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj b u₁ → G.Adj z u₂ → False := by
    intro u₁ u₂ hu₁ hu₂ hbu₁ hzu₂
    by_cases hu : u₁ = u₂
    · subst hu
      exact no_cycle5 (hg.trans' (by decide)) hbx hex.symm hez hzu₂ hbu₁.symm
        (hr_e b e (Or.inr hrb) (Or.inl rfl)) (hr_e b z (Or.inr hrb) (Or.inr hez))
        hzx.symm (he_h x u₁ (Or.inr hex) (Or.inr hu₁)) (he_h e u₁ (Or.inl rfl) (Or.inr hu₁))
    · refine no_cycle7 hg hbx hex.symm hez hzu₂ hu₂.symm hu₁ hbu₁.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hr_e b x (Or.inr hrb) (Or.inr hex), hr_e b e (Or.inr hrb) (Or.inl rfl),
          hr_e b z (Or.inr hrb) (Or.inr hez), hr_h b u₂ (Or.inr hrb) (Or.inr hu₂),
          hr_h b h (Or.inr hrb) (Or.inl rfl), hr_h b u₁ (Or.inr hrb) (Or.inr hu₁)⟩,
        ⟨hex.symm.ne, hzx.symm, he_h x u₂ (Or.inr hex) (Or.inr hu₂),
          he_h x h (Or.inr hex) (Or.inl rfl), he_h x u₁ (Or.inr hex) (Or.inr hu₁)⟩,
        ⟨hez.ne, he_h e u₂ (Or.inl rfl) (Or.inr hu₂), hhe.symm, he_h e u₁ (Or.inl rfl) (Or.inr hu₁)⟩,
        ⟨he_h z u₂ (Or.inr hez) (Or.inr hu₂), he_h z h (Or.inr hez) (Or.inl rfl),
          he_h z u₁ (Or.inr hez) (Or.inr hu₁)⟩,
        ⟨hu₂.symm.ne, Ne.symm hu⟩, hu₁.ne⟩
  have hno_cw_h : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj c u₁ → G.Adj w u₂ → False := by
    intro u₁ u₂ hu₁ hu₂ hcu₁ hwu₂
    by_cases hu : u₁ = u₂
    · subst hu
      exact no_cycle5 (hg.trans' (by decide)) hcy hfy.symm hfw hwu₂ hcu₁.symm
        (hr_f c f (Or.inr hrc) (Or.inl rfl)) (hr_f c w (Or.inr hrc) (Or.inr hfw))
        hwy.symm (hf_h y u₁ (Or.inr hfy) (Or.inr hu₁)) (hf_h f u₁ (Or.inl rfl) (Or.inr hu₁))
    · refine no_cycle7 hg hcy hfy.symm hfw hwu₂ hu₂.symm hu₁ hcu₁.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hr_f c y (Or.inr hrc) (Or.inr hfy), hr_f c f (Or.inr hrc) (Or.inl rfl),
          hr_f c w (Or.inr hrc) (Or.inr hfw), hr_h c u₂ (Or.inr hrc) (Or.inr hu₂),
          hr_h c h (Or.inr hrc) (Or.inl rfl), hr_h c u₁ (Or.inr hrc) (Or.inr hu₁)⟩,
        ⟨hfy.symm.ne, hwy.symm, hf_h y u₂ (Or.inr hfy) (Or.inr hu₂),
          hf_h y h (Or.inr hfy) (Or.inl rfl), hf_h y u₁ (Or.inr hfy) (Or.inr hu₁)⟩,
        ⟨hfw.ne, hf_h f u₂ (Or.inl rfl) (Or.inr hu₂), hhf.symm, hf_h f u₁ (Or.inl rfl) (Or.inr hu₁)⟩,
        ⟨hf_h w u₂ (Or.inr hfw) (Or.inr hu₂), hf_h w h (Or.inr hfw) (Or.inl rfl),
          hf_h w u₁ (Or.inr hfw) (Or.inr hu₁)⟩,
        ⟨hu₂.symm.ne, Ne.symm hu⟩, hu₁.ne⟩
  have bc_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → (G.Adj b u₁ ∨ G.Adj c u₁) →
      (G.Adj b u₂ ∨ G.Adj c u₂) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ h1 h2
    rcases h1 with h1b | h1c <;> rcases h2 with h2b | h2c
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hhD hhr.symm hrb hrb hu₁ hu₂ h1b h2b).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hhD hhr.symm hrb hrc hu₁ hu₂ h1b h2c).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hhD hhr.symm hrc hrb hu₁ hu₂ h1c h2b).2
    · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD hhD hhr.symm hrc hrc hu₁ hu₂ h1c h2c).2
  have z_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj z u₁ → G.Adj z u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 => (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff heD hhD hhe.symm hez hez hu₁ hu₂ h1 h2).2
  have w_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj w u₁ → G.Adj w u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 => (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hfD hhD hhf.symm hfw hfw hu₁ hu₂ h1 h2).2
  -- Show deg(h) = 2 (same 3-tag pigeonhole as Lemma 3.8!)
  have hdeg_h : G.degree h = 2 := by
    have hge2 := hdeg h
    by_contra hne2
    have hge3 : 3 ≤ (G.neighborFinset h).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset h).card)
    let rest := (G.neighborFinset h).erase u₁
    have hrest2 : 1 < rest.card := by simp only [rest, Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂', u₃, hu₃', hu23⟩ := Finset.one_lt_card.mp hrest2
    have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂').1.symm
    have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₃').1.symm
    have hu₁a := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
    have hu₂a := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu₂').2
    have hu₃a := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu₃').2
    have hhit : ∀ u, G.Adj h u → (G.Adj b u ∨ G.Adj c u) ∨ G.Adj z u ∨ G.Adj w u := by
      intro u hu
      obtain ⟨s, hsT, hsu⟩ := hblocked u hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
      rcases hsT with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hsu)
      · exact Or.inl (Or.inr hsu)
      · exact Or.inr (Or.inl hsu)
      · exact Or.inr (Or.inr hsu)
    have hcontra_3 : ∀ a₁ a₂ a₃, G.Adj h a₁ → G.Adj h a₂ → G.Adj h a₃ →
        (G.Adj b a₁ ∨ G.Adj c a₁) → G.Adj z a₂ → G.Adj w a₃ → False := by
      intro a₁ a₂ a₃ ha₁ ha₂ ha₃ hbc₁ hza₂ hwa₃
      rcases hbc₁ with hba₁ | hca₁
      · exact hno_bz_h a₁ a₂ ha₁ ha₂ hba₁ hza₂
      · exact hno_cw_h a₁ a₃ ha₁ ha₃ hca₁ hwa₃
    rcases hhit u₁ hu₁a with h1 | h1 | h1 <;>
      rcases hhit u₂ hu₂a with h2 | h2 | h2 <;>
      rcases hhit u₃ hu₃a with h3 | h3 | h3
    all_goals first
      | exact hu12 (bc_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (bc_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (bc_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hu12 (z_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (z_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (z_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hu12 (w_uniq _ _ hu₁a hu₂a h1 h2)
      | exact hu13 (w_uniq _ _ hu₁a hu₃a h1 h3)
      | exact hu23 (w_uniq _ _ hu₂a hu₃a h2 h3)
      | exact hcontra_3 u₁ u₂ u₃ hu₁a hu₂a hu₃a h1 h2 h3
      | exact hcontra_3 u₁ u₃ u₂ hu₁a hu₃a hu₂a h1 h3 h2
      | exact hcontra_3 u₂ u₁ u₃ hu₂a hu₁a hu₃a h2 h1 h3
      | exact hcontra_3 u₂ u₃ u₁ hu₂a hu₃a hu₁a h2 h3 h1
      | exact hcontra_3 u₃ u₁ u₂ hu₃a hu₁a hu₂a h3 h1 h2
      | exact hcontra_3 u₃ u₂ u₁ hu₃a hu₂a hu₁a h3 h2 h1
  -- Now C_h = {u, v}: exclude {b, w} and {c, z} via Claim A (giving 9-cycle with deg(r)=deg(h)=2 -> C_9)!
  have hCh2 : 1 < (G.neighborFinset h).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_h]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hCh2
  have hhu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  have hhv := (SimpleGraph.mem_neighborFinset G _ _).mp hv
  obtain ⟨su, hsuT, hsu⟩ := hblocked u hhu
  obtain ⟨sv, hsvT, hsv⟩ := hblocked v hhv
  have hno_bw_h : ∀ u' v', G.Adj h u' → G.Adj h v' → u' ≠ v' → G.Adj b u' → G.Adj w v' → False := by
    intro u' v' hu' hv' huv' hbu' hwv'
    let C' : NineCycleTwoLow G D :=
      { d := r, a := b, x := u', e := h, p := v', q := w, f := f, y := y, b := c
        hdD := hrD, heD := hhD, hfD := hfD, hde := hhr.symm, hdf := hrf, hef := hhf
        hda := hrb, hax := hbu', hex := hu', hep := hv', hpq := hwv'.symm, hfq := hfw,
        hfy := hfy, hby := hcy, hdb := hrc, hab := hbc, hxp := huv', hqy := hwy }
    exact hnotC9 (nine_cycle_two_deg_two_iso_cycleGraph9 hconn hg hdeg hwvc heff C' hdeg_r hdeg_h)
  have hno_cz_h : ∀ u' v', G.Adj h u' → G.Adj h v' → u' ≠ v' → G.Adj c u' → G.Adj z v' → False := by
    intro u' v' hu' hv' huv' hcu' hzv'
    let C' : NineCycleTwoLow G D :=
      { d := r, a := c, x := u', e := h, p := v', q := z, f := e, y := x, b := b
        hdD := hrD, heD := hhD, hfD := heD, hde := hhr.symm, hdf := hre, hef := hhe
        hda := hrc, hax := hcu', hex := hu', hep := hv', hpq := hzv'.symm, hfq := hez,
        hfy := hex, hby := hbx, hdb := hrb, hab := hbc.symm, hxp := huv', hqy := hzx }
    exact hnotC9 (nine_cycle_two_deg_two_iso_cycleGraph9 hconn hg hdeg hwvc heff C' hdeg_r hdeg_h)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsuT hsvT
  rcases hsuT with rfl | rfl | rfl | rfl <;> rcases hsvT with rfl | rfl | rfl | rfl
  · exact (huv (bc_uniq _ _ hhu hhv (Or.inl hsu) (Or.inl hsv))).elim
  · exact (huv (bc_uniq _ _ hhu hhv (Or.inl hsu) (Or.inr hsv))).elim
  · exact (hno_bz_h u v hhu hhv hsu hsv).elim
  · exact (hno_bw_h u v hhu hhv huv hsu hsv).elim
  · exact (huv (bc_uniq _ _ hhu hhv (Or.inr hsu) (Or.inl hsv))).elim
  · exact (huv (bc_uniq _ _ hhu hhv (Or.inr hsu) (Or.inr hsv))).elim
  · exact (hno_cz_h u v hhu hhv huv hsu hsv).elim
  · exact (hno_cw_h u v hhu hhv hsu hsv).elim
  · exact (hno_bz_h v u hhv hhu hsv hsu).elim
  · exact (hno_cz_h v u hhv hhu huv.symm hsv hsu).elim
  · exact (huv (z_uniq _ _ hhu hhv hsu hsv)).elim
  · exact ⟨h, hhD, hhr, hhe, hhf, hdeg_h, u, v, hhu, hhv, huv, hsu, hsv.symm⟩
  · exact (hno_bw_h v u hhv hhu huv.symm hsv hsu).elim
  · exact (hno_cw_h v u hhv hhu hsv hsu).elim
  · exact ⟨h, hhD, hhr, hhe, hhf, hdeg_h, v, u, hhv, hhu, huv.symm, hsv, hsu.symm⟩
  · exact (huv (w_uniq _ _ hhu hhv hsu hsv)).elim

/-- **MAIN THEOREM 1 (Complete Characterization of Girth ≥ 8 Well-ve-Covered Graphs):**
    Every finite connected well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) ≥ 8`
    is isomorphic to `C_9` (`SimpleGraph.cycleGraph 9`). -/
theorem wellVECovered_girth_ge_eight_iso_cycleGraph9 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hg : (8 : ℕ∞) ≤ G.egirth)
    (hwvc : IsWellVECovered G) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 9) := by
  classical
  by_contra hnotC9
  -- 1. Efficient dominating set D and degree-2 center r ∈ D
  obtain ⟨D, heff⟩ := exists_efficient_dom hg (fun v => by have := hdeg v; omega) hwvc
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hDne : D.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨d, hd, _, _⟩ := efficientDom_exists_center heff v₀
    exact ⟨d, hd⟩
  obtain ⟨r, hrD, hdeg_r⟩ := exists_deg_two_center hg hdeg hwvc heff hDne
  -- 2. C_r = {b, c}, neighbors x ∈ N(b)\{r}, y ∈ N(c)\{r}, centers e, f ∈ D
  have hCr2 : 1 < (G.neighborFinset r).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_r]; omega
  obtain ⟨b, hb_m, c, hc_m, hbc⟩ := Finset.one_lt_card.mp hCr2
  have hrb := (SimpleGraph.mem_neighborFinset G _ _).mp hb_m
  have hrc := (SimpleGraph.mem_neighborFinset G _ _).mp hc_m
  have hCr : G.neighborFinset r = {b, c} := neighborFinset_eq_pair_of_deg_two hdeg_r hrb hrc hbc
  have hxb_ex : ((G.neighborFinset b).erase r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hrb.symm),
      SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg b; omega
  obtain ⟨x, hx_er⟩ := hxb_ex
  have hxr : x ≠ r := (Finset.mem_erase.mp hx_er).1
  have hbx : G.Adj b x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx_er).2
  have hyc_ex : ((G.neighborFinset c).erase r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hrc.symm),
      SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg c; omega
  obtain ⟨y, hy_er⟩ := hyc_ex
  have hyr : y ≠ r := (Finset.mem_erase.mp hy_er).1
  have hcy : G.Adj c y := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hy_er).2
  have hxD : x ∉ D := fun h => hxr (heff.2.2 b (fun hbD => heff.1 r hrD b hbD hrb) x h r hrD hbx.symm hrb)
  have hyD : y ∉ D := fun h => hyr (heff.2.2 c (fun hcD => heff.1 r hrD c hcD hrc) y h r hrD hcy.symm hrc)
  obtain ⟨e, heD, hex_or, _⟩ := efficientDom_exists_center heff x
  have hex : G.Adj e x := hex_or.resolve_left (fun h => hxD (h ▸ heD))
  obtain ⟨f, hfD, hfy_or, _⟩ := efficientDom_exists_center heff y
  have hfy : G.Adj f y := hfy_or.resolve_left (fun h => hyD (h ▸ hfD))
  have hre : r ≠ e := fun h => efficientDom_block_indep (hg.trans' (by decide)) heff hrb (h ▸ hex) hbx
  have hrf : r ≠ f := fun h => efficientDom_block_indep (hg.trans' (by decide)) heff hrc (h ▸ hfy) hcy
  have hef : e ≠ f := fun h => by
    subst h
    exact hbc (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hrD heD hre
      hrb hrc hex hfy hbx hcy).1
  have hr_e : ∀ u v, (u = r ∨ G.Adj r u) → (v = e ∨ G.Adj e v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hrD heD hre hu hv
  have hr_f : ∀ u v, (u = r ∨ G.Adj r u) → (v = f ∨ G.Adj f v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff hrD hfD hrf hu hv
  have he_f : ∀ u v, (u = e ∨ G.Adj e u) → (v = f ∨ G.Adj f v) → u ≠ v :=
    fun _ _ hu hv => efficientDom_closed_disjoint heff heD hfD hef hu hv
  -- 3. Unified Case C1 / C2: For EVERY z ∈ C_e \ {x}, assign a partner w_z ∈ C_f \ {y}
  --    so that Claim B gives a deg-2 center h_z ∈ D \ {r, e, f} with C_{h_z} = {u_z, v_z},
  --    z ~ u_z, v_z ~ w_z!
  let Zset : Finset V := (G.neighborFinset e).erase x
  have hassign : ∀ z ∈ Zset, ∃ w, G.Adj f w ∧ w ≠ y ∧ ¬G.Adj z w ∧
      (∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = z ∨ v = w) := by
    by_cases hedge : ∃ z₀ w₀, G.Adj e z₀ ∧ G.Adj f w₀ ∧ G.Adj z₀ w₀
    · rcases hedge with ⟨z₀, w₀, hez₀, hfw₀, hz₀w₀⟩
      have hz₀x : z₀ ≠ x := by
        intro h; subst z₀
        have hw₀y : w₀ ≠ y := fun h' => no_cycle5 (hg.trans' (by decide)) hrb hbx (h' ▸ hz₀w₀) hcy.symm hrc.symm
          (hr_e r x (Or.inl rfl) (Or.inr hex)) (hr_f r y (Or.inl rfl) (Or.inr hfy))
          (hr_f b y (Or.inr hrb) (Or.inr hfy)) hbc (hr_e c x (Or.inr hrc) (Or.inr hex)).symm
        refine no_cycle7 hg hrb hbx hz₀w₀ hfw₀.symm hfy hcy.symm hrc.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hrb.ne, hr_e r x (Or.inl rfl) (Or.inr hex), hr_f r w₀ (Or.inl rfl) (Or.inr hfw₀),
            hrf, hr_f r y (Or.inl rfl) (Or.inr hfy), hrc.ne⟩,
          ⟨hr_e b x (Or.inr hrb) (Or.inr hex), hr_f b w₀ (Or.inr hrb) (Or.inr hfw₀),
            hr_f b f (Or.inr hrb) (Or.inl rfl), hr_f b y (Or.inr hrb) (Or.inr hfy), hbc⟩,
          ⟨he_f x w₀ (Or.inr hex) (Or.inr hfw₀), he_f x f (Or.inr hex) (Or.inl rfl),
            he_f x y (Or.inr hex) (Or.inr hfy), (hr_e c x (Or.inr hrc) (Or.inr hex)).symm⟩,
          ⟨hfw₀.symm.ne, hw₀y, (hr_f c w₀ (Or.inr hrc) (Or.inr hfw₀)).symm⟩,
          ⟨hfy.ne, (hr_f c f (Or.inr hrc) (Or.inl rfl)).symm⟩,
          (hr_f c y (Or.inr hrc) (Or.inr hfy)).symm⟩
      have hw₀y : w₀ ≠ y := by
        intro h; subst w₀
        refine no_cycle7 hg hrb hbx hex.symm hez₀ hz₀w₀ hcy.symm hrc.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hrb.ne, hr_e r x (Or.inl rfl) (Or.inr hex), hre,
            hr_e r z₀ (Or.inl rfl) (Or.inr hez₀), hr_f r y (Or.inl rfl) (Or.inr hfy), hrc.ne⟩,
          ⟨hr_e b x (Or.inr hrb) (Or.inr hex), hr_e b e (Or.inr hrb) (Or.inl rfl),
            hr_e b z₀ (Or.inr hrb) (Or.inr hez₀), hr_f b y (Or.inr hrb) (Or.inr hfy), hbc⟩,
          ⟨hex.symm.ne, hz₀x.symm, he_f x y (Or.inr hex) (Or.inr hfy),
            (hr_e c x (Or.inr hrc) (Or.inr hex)).symm⟩,
          ⟨hez₀.ne, he_f e y (Or.inl rfl) (Or.inr hfy), (hr_e c e (Or.inr hrc) (Or.inl rfl)).symm⟩,
          ⟨he_f z₀ y (Or.inr hez₀) (Or.inr hfy), (hr_e c z₀ (Or.inr hrc) (Or.inr hez₀)).symm⟩,
          (hr_f c y (Or.inr hrc) (Or.inr hfy)).symm⟩
      -- By Claim A, deg(f) ≥ 3 (else 9-cycle (r, b, x, e, z₀, w₀, f, y, c) with deg(r)=deg(f)=2 -> C_9!)
      have hdeg_f3 : 3 ≤ G.degree f := by
        have := hdeg f
        by_contra hlt
        have hf2 : G.degree f = 2 := by omega
        let C' : NineCycleTwoLow G D :=
          { d := r, a := c, x := y, e := f, p := w₀, q := z₀, f := e, y := x, b := b
            hdD := hrD, heD := hfD, hfD := heD, hde := hrf, hdf := hre, hef := hef.symm
            hda := hrc, hax := hcy, hex := hfy, hep := hfw₀, hpq := hz₀w₀.symm, hfq := hez₀,
            hfy := hex, hby := hbx, hdb := hrb, hab := hbc.symm, hxp := hw₀y.symm, hqy := hz₀x }
        exact hnotC9 (nine_cycle_two_deg_two_iso_cycleGraph9 hconn hg hdeg hwvc heff C' hdeg_r hf2)
      -- Pick w₁ ∈ C_f \ {y, w₀}
      have hCf_rem : (((G.neighborFinset f).erase y).erase w₀).Nonempty := by
        rw [← Finset.card_pos]
        have hw₀_in : w₀ ∈ (G.neighborFinset f).erase y :=
          Finset.mem_erase.mpr ⟨hw₀y, (SimpleGraph.mem_neighborFinset G _ _).mpr hfw₀⟩
        rw [Finset.card_erase_of_mem hw₀_in,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy),
          SimpleGraph.card_neighborFinset_eq_degree]
        omega
      obtain ⟨w₁, hw₁_m⟩ := hCf_rem
      have hw₁w₀ : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁_m).1
      have hw₁y : w₁ ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁_m).2).1
      have hfw₁ : G.Adj f w₁ :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁_m).2).2
      intro z hzZ
      have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      by_cases hzz₀ : z = z₀
      · subst hzz₀
        refine ⟨w₁, hfw₁, hw₁y, fun h => hw₁w₀ (efficientDom_block_at_most_one_edge (hg.trans' (by decide))
          heff heD hfD hef hez₀ hez₀ hfw₁ hfw₀ h hz₀w₀).2,
          fun u v heu hfv huv => Or.inl (efficientDom_block_at_most_one_edge (hg.trans' (by decide))
            heff heD hfD hef heu hez₀ hfv hfw₀ huv hz₀w₀).1⟩
      · refine ⟨w₀, hfw₀, hw₀y, fun h => hzz₀ (efficientDom_block_at_most_one_edge (hg.trans' (by decide))
          heff heD hfD hef hez hez₀ hfw₀ hfw₀ h hz₀w₀).1,
          fun u v heu hfv huv => Or.inr (efficientDom_block_at_most_one_edge (hg.trans' (by decide))
            heff heD hfD hef heu hez₀ hfv hfw₀ huv hz₀w₀).2⟩
    · push Not at hedge
      have hw_ex : ((G.neighborFinset f).erase y).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg f; omega
      obtain ⟨w₀, hw₀_m⟩ := hw_ex
      have hw₀y : w₀ ≠ y := (Finset.mem_erase.mp hw₀_m).1
      have hfw₀ : G.Adj f w₀ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw₀_m).2
      intro z hzZ
      have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      exact ⟨w₀, hfw₀, hw₀y, hedge z w₀ hez hfw₀, fun u v heu hfv huv => (hedge u v heu hfv huv).elim⟩
  -- 4. Choose (h_z, u_z, v_z, w_z) for every z ∈ Zset via Claim B!
  have hex_quad : ∀ z : V, ∃ quad : (V × V) × (V × V), z ∈ Zset →
      let h := quad.1.1; let u := quad.1.2; let v := quad.2.1; let w := quad.2.2
      h ∈ D ∧ h ≠ r ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 2 ∧
      G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj z u ∧ G.Adj v w ∧ G.Adj f w ∧ w ≠ y := by
    intro z
    by_cases hzZ : z ∈ Zset
    · have hzx : z ≠ x := (Finset.mem_erase.mp hzZ).1
      have hez : G.Adj e z := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      obtain ⟨w, hfw, hwy, hzw_not, hcov⟩ := hassign z hzZ
      obtain ⟨h, hhD, hhr, hhe, hhf, hdegh, u, v, hhu, hhv, huv, hzu, hvw⟩ :=
        three_center_exchange_g8 hconn hg hdeg hwvc hnotC9 heff hrD heD hfD hre hrf hef
          hdeg_r hrb hrc hbc hbx hex hcy hfy hez hzx hfw hwy hzw_not hcov
      exact ⟨((h, u), (v, w)), fun _ => ⟨hhD, hhr, hhe, hhf, hdegh, hhu, hhv, huv, hzu, hvw, hfw, hwy⟩⟩
    · exact ⟨((r, b), (c, y)), fun h => (hzZ h).elim⟩
  choose quad hquad using hex_quad
  let hf : V → V := fun z => (quad z).1.1
  let uf : V → V := fun z => (quad z).1.2
  let vf : V → V := fun z => (quad z).2.1
  let wf : V → V := fun z => (quad z).2.2
  -- hf and uf are injective on Zset (≤ 1 edge between C_e and C_{hf z}!)
  have hf_inj : Set.InjOn hf Zset := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hh₁, _, hhe₁, _, _, hhu₁, _, _, hzu₁, _, _, _⟩ := hquad z₁ hz₁
    obtain ⟨_, _, _, _, _, hhu₂, _, _, hzu₂, _, _, _⟩ := hquad z₂ hz₂
    have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁).2
    have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂).2
    have hhu₂' : G.Adj (hf z₁) (uf z₂) := by rw [heq]; exact hhu₂
    exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff heD hh₁ hhe₁.symm
      hez₁ hez₂ hhu₁ hhu₂' hzu₁ hzu₂).1
  have uf_inj : Set.InjOn uf Zset := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    obtain ⟨hh₁, _, _, _, _, hhu₁, _, _, _, _, _, _⟩ := hquad z₁ hz₁
    obtain ⟨hh₂, _, _, _, _, hhu₂, _, _, _, _, _, _⟩ := hquad z₂ hz₂
    exact efficientDom_closed_disjoint heff hh₁ hh₂ (fun h => hne (hf_inj hz₁ hz₂ h))
      (Or.inr hhu₁) (Or.inr hhu₂) heq
  -- 5. Build the |D| - 1 kill set S_kill = (D \ U) ∪ X!
  let U : Finset V := insert r (insert e (Zset.image hf))
  let X : Finset V := insert b (Zset.image uf)
  let Skill : Finset V := (D \ U) ∪ X
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨z, hzZ, rfl⟩
    · exact hrD
    · exact heD
    · exact (hquad z hzZ).1
  have hdisj_UX : Disjoint (D \ U) X := by
    rw [Finset.disjoint_left]
    intro v hv hvX
    have hvD := (Finset.mem_sdiff.mp hv).1
    simp only [X, Finset.mem_insert, Finset.mem_image] at hvX
    rcases hvX with hvb | ⟨z, hzZ, rfl⟩
    · rw [hvb] at hvD; exact heff.1 r hrD b hvD hrb
    · exact heff.1 (hf z) (hquad z hzZ).1 (uf z) hvD (hquad z hzZ).2.2.2.2.2.1
  -- Independence of X (all edges give 5-cycles through e!)
  have hXind : IsIndep G X := by
    have hno_bu : ∀ z ∈ Zset, ¬G.Adj b (uf z) := by
      intro z hzZ hadj
      obtain ⟨hh, hhr, hhe, _, _, hhu, _, _, hzu, _, _, _⟩ := hquad z hzZ
      have hzx := (Finset.mem_erase.mp hzZ).1
      have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      exact no_cycle5 (hg.trans' (by decide)) hbx hex.symm hez hzu hadj.symm
        (hr_e b e (Or.inr hrb) (Or.inl rfl)) (hr_e b z (Or.inr hrb) (Or.inr hez))
        hzx.symm
        (efficientDom_closed_disjoint heff heD hh hhe.symm (Or.inr hex) (Or.inr hhu))
        (efficientDom_closed_disjoint heff heD hh hhe.symm (Or.inl rfl) (Or.inr hhu))
    have hno_uu : ∀ z₁ ∈ Zset, ∀ z₂ ∈ Zset, z₁ ≠ z₂ → ¬G.Adj (uf z₁) (uf z₂) := by
      intro z₁ hz₁ z₂ hz₂ hne hadj
      obtain ⟨hh₁, _, hhe₁, _, _, hhu₁, _, _, hzu₁, _, _, _⟩ := hquad z₁ hz₁
      obtain ⟨hh₂, _, hhe₂, _, _, hhu₂, _, _, hzu₂, _, _, _⟩ := hquad z₂ hz₂
      have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁).2
      have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂).2
      exact no_cycle5 (hg.trans' (by decide)) hzu₁.symm hez₁.symm hez₂ hzu₂ hadj.symm
        (efficientDom_closed_disjoint heff hh₁ heD hhe₁ (Or.inr hhu₁) (Or.inl rfl))
        (efficientDom_closed_disjoint heff hh₁ heD hhe₁ (Or.inr hhu₁) (Or.inr hez₂))
        hne
        (efficientDom_closed_disjoint heff heD hh₂ hhe₂.symm (Or.inr hez₁) (Or.inr hhu₂))
        (efficientDom_closed_disjoint heff heD hh₂ hhe₂.symm (Or.inl rfl) (Or.inr hhu₂))
    intro v₁ hv₁ v₂ hv₂ hadj
    simp only [X, Finset.mem_insert, Finset.mem_image] at hv₁ hv₂
    rcases hv₁ with rfl | ⟨z₁, hz₁, rfl⟩ <;> rcases hv₂ with rfl | ⟨z₂, hz₂, rfl⟩
    · exact G.ne_of_adj hadj rfl
    · exact hno_bu z₂ hz₂ hadj
    · exact hno_bu z₁ hz₁ hadj.symm
    · by_cases h12 : z₁ = z₂
      · subst h12; exact G.ne_of_adj hadj rfl
      · exact hno_uu z₁ hz₁ z₂ hz₂ h12 hadj
  have hSkill_ind : IsIndep G Skill := by
    intro v₁ hv₁ v₂ hv₂ hadj
    rcases Finset.mem_union.mp hv₁ with h1 | h1 <;> rcases Finset.mem_union.mp hv₂ with h2 | h2
    · exact heff.1 v₁ (Finset.mem_sdiff.mp h1).1 v₂ (Finset.mem_sdiff.mp h2).1 hadj
    · have h1D := (Finset.mem_sdiff.mp h1).1
      have h1U := (Finset.mem_sdiff.mp h1).2
      simp only [U, Finset.mem_insert, Finset.mem_image, not_or] at h1U
      simp only [X, Finset.mem_insert, Finset.mem_image] at h2
      rcases h2 with rfl | ⟨z, hzZ, rfl⟩
      · exact efficientDom_closed_disjoint heff h1D hrD h1U.1 (Or.inr hadj) (Or.inr hrb) rfl
      · exact efficientDom_closed_disjoint heff h1D (hquad z hzZ).1
          (fun h => h1U.2.2 ⟨z, hzZ, h.symm⟩) (Or.inr hadj) (Or.inr (hquad z hzZ).2.2.2.2.2.1) rfl
    · have h2D := (Finset.mem_sdiff.mp h2).1
      have h2U := (Finset.mem_sdiff.mp h2).2
      simp only [U, Finset.mem_insert, Finset.mem_image, not_or] at h2U
      simp only [X, Finset.mem_insert, Finset.mem_image] at h1
      rcases h1 with rfl | ⟨z, hzZ, rfl⟩
      · exact efficientDom_closed_disjoint heff h2D hrD h2U.1 (Or.inr hadj.symm) (Or.inr hrb) rfl
      · exact efficientDom_closed_disjoint heff h2D (hquad z hzZ).1
          (fun h => h2U.2.2 ⟨z, hzZ, h.symm⟩) (Or.inr hadj.symm) (Or.inr (hquad z hzZ).2.2.2.2.2.1) rfl
    · exact hXind v₁ h1 v₂ h2 hadj
  -- Ve-domination of Skill: undominated vertices lie in {c, e} ∪ {vf z : z ∈ Zset}, which is independent!
  have hSkill_ve : IsVEDominating G Skill := by
    rw [isVEDominating_iff_indep_undom]
    intro v₁ v₂ hv₁ hv₂ hadj
    have hloc : ∀ q, ¬IsDominatedBy G Skill q → q = c ∨ q = e ∨ ∃ z ∈ Zset, q = vf z := by
      intro q hq
      obtain ⟨h, hhD, hq_or, _⟩ := efficientDom_exists_center heff q
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_image] at hhU
        rcases hhU with hhr' | hhe' | ⟨z, hzZ, hhz'⟩
        · rw [hhr'] at hq_or
          rcases hq_or with rfl | hadj'
          · exact (hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [X]), hrb.symm⟩)).elim
          · have hm : q ∈ G.neighborFinset r := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'
            rw [hCr] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact (hq (Or.inl (Finset.mem_union_right _ (by simp [X])))).elim
            · exact Or.inl rfl
        · rw [hhe'] at hq_or
          rcases hq_or with rfl | hadj'
          · exact Or.inr (Or.inl rfl)
          · by_cases hqx : q = x
            · subst hqx; exact (hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [X]), hbx⟩)).elim
            · have hqZ : q ∈ Zset := Finset.mem_erase.mpr ⟨hqx, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'⟩
              exact (hq (Or.inr ⟨uf q, Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem uf hqZ)), (hquad q hqZ).2.2.2.2.2.2.2.2.1.symm⟩)).elim
        · rw [← hhz'] at hq_or
          obtain ⟨_, _, _, _, hdegh, hhu, hhv, huv, _, _, _, _⟩ := hquad z hzZ
          rcases hq_or with rfl | hadj'
          · exact (hq (Or.inr ⟨uf z, Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem uf hzZ)), hhu.symm⟩)).elim
          · have hCh : G.neighborFinset (hf z) = {uf z, vf z} :=
              neighborFinset_eq_pair_of_deg_two hdegh hhu hhv huv
            have hm : q ∈ G.neighborFinset (hf z) := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'
            rw [hCh] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact (hq (Or.inl (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem uf hzZ))))).elim
            · exact Or.inr (Or.inr ⟨z, hzZ, rfl⟩)
      · exfalso
        have hhS : h ∈ Skill := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hq_or with rfl | hadj'
        · exact hq (Or.inl hhS)
        · exact hq (Or.inr ⟨h, hhS, hadj'⟩)
    -- Every pair in {c, e} ∪ {vf z} is non-adjacent (3-cycles, 5-cycles, or efficiency of D!)
    have hno_ce : ¬G.Adj c e := fun h => hr_e c c (Or.inr hrc) (Or.inr h.symm) rfl
    have hno_ev : ∀ z ∈ Zset, ¬G.Adj e (vf z) := fun z hzZ h =>
      efficientDom_closed_disjoint heff heD (hquad z hzZ).1 (hquad z hzZ).2.2.1.symm
        (Or.inr h) (Or.inr (hquad z hzZ).2.2.2.2.2.2.1) rfl
    have hno_cv : ∀ z ∈ Zset, ¬G.Adj c (vf z) := by
      intro z hzZ h
      obtain ⟨hh, _, _, hhf, _, _, hhv, _, _, hvw, hfw, hwy⟩ := hquad z hzZ
      exact no_cycle5 (hg.trans' (by decide)) hcy hfy.symm hfw hvw.symm h.symm
        (hr_f c f (Or.inr hrc) (Or.inl rfl)) (hr_f c (wf z) (Or.inr hrc) (Or.inr hfw))
        hwy.symm
        (efficientDom_closed_disjoint heff hfD hh hhf.symm (Or.inr hfy) (Or.inr hhv))
        (efficientDom_closed_disjoint heff hfD hh hhf.symm (Or.inl rfl) (Or.inr hhv))
    have hno_vv : ∀ z₁ ∈ Zset, ∀ z₂ ∈ Zset, z₁ ≠ z₂ → ¬G.Adj (vf z₁) (vf z₂) := by
      intro z₁ hz₁ z₂ hz₂ hne h
      obtain ⟨hh₁, _, _, hhf₁, _, _, hhv₁, _, _, hvw₁, hfw₁, _⟩ := hquad z₁ hz₁
      obtain ⟨hh₂, _, _, hhf₂, _, _, hhv₂, _, _, hvw₂, hfw₂, _⟩ := hquad z₂ hz₂
      by_cases hw : wf z₁ = wf z₂
      · have hvw₂' : G.Adj (wf z₁) (vf z₂) := by rw [hw]; exact hvw₂.symm
        exact no_cycle3 (hg.trans' (by decide)) hvw₁ hvw₂' h.symm
      · exact no_cycle5 (hg.trans' (by decide)) hvw₁ hfw₁.symm hfw₂ hvw₂.symm h.symm
          (efficientDom_closed_disjoint heff hh₁ hfD hhf₁ (Or.inr hhv₁) (Or.inl rfl))
          (efficientDom_closed_disjoint heff hh₁ hfD hhf₁ (Or.inr hhv₁) (Or.inr hfw₂))
          hw
          (efficientDom_closed_disjoint heff hfD hh₂ hhf₂.symm (Or.inr hfw₁) (Or.inr hhv₂))
          (efficientDom_closed_disjoint heff hfD hh₂ hhf₂.symm (Or.inl rfl) (Or.inr hhv₂))
    rcases hloc v₁ hv₁ with rfl | rfl | ⟨z₁, hz₁, rfl⟩ <;>
      rcases hloc v₂ hv₂ with rfl | rfl | ⟨z₂, hz₂, rfl⟩
    · exact G.ne_of_adj hadj rfl
    · exact hno_ce hadj
    · exact hno_cv z₂ hz₂ hadj
    · exact hno_ce hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hno_ev z₂ hz₂ hadj
    · exact hno_cv z₁ hz₁ hadj.symm
    · exact hno_ev z₁ hz₁ hadj.symm
    · by_cases h12 : z₁ = z₂
      · subst h12; exact G.ne_of_adj hadj rfl
      · exact hno_vv z₁ hz₁ z₂ hz₂ h12 hadj
  -- 6. Compute |Skill| = |D| - 1 < |D|, contradicting well-ve-coveredness!
  have hr_not_im : r ∉ Zset.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩; exact (hquad z hzZ).2.1 heq
  have he_not_im : e ∉ Zset.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩; exact (hquad z hzZ).2.2.1 heq
  have hb_not_im : b ∉ Zset.image uf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩
    exact efficientDom_closed_disjoint heff hrD (hquad z hzZ).1 (hquad z hzZ).2.1.symm
      (Or.inr hrb) (Or.inr (hquad z hzZ).2.2.2.2.2.1) heq.symm
  have hUcard : U.card = Zset.card + 2 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [hre, hr_not_im]),
      Finset.card_insert_of_notMem he_not_im, Finset.card_image_of_injOn hf_inj]
  have hXcard : X.card = Zset.card + 1 := by
    simp only [X]
    rw [Finset.card_insert_of_notMem hb_not_im, Finset.card_image_of_injOn uf_inj]
  have hSkill_card : Skill.card = D.card - 1 := by
    rw [Finset.card_union_of_disjoint hdisj_UX, Finset.card_sdiff_of_subset hUsub, hUcard, hXcard]
    have hle : Zset.card + 2 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  have hle := card_le_of_isIndepVEDom hwvc hDmin ⟨hSkill_ind, hSkill_ve⟩
  have hDpos : 2 ≤ D.card := by
    have : Zset.card + 2 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  omega

/-! ### Corollaries settling Conjecture 5.5 and unifying Theorems 3.2, 3.9, 4.4 of arXiv:2612.08962 -/

/-- `SimpleGraph.cycleGraph 9` has extended girth `9` (in particular, `egirth ≠ 8` and `egirth < 10`). -/
lemma cycleGraph9_egirth : (SimpleGraph.cycleGraph 9).egirth = 9 := by
  apply le_antisymm
  · have hc : (SimpleGraph.cycleGraph.cycle 6).IsCycle := SimpleGraph.cycleGraph.isCycle_cycle (n := 6)
    have hle := hc.egirth_le_length
    simpa [SimpleGraph.cycleGraph.length_cycle] using hle
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have hlen : 9 ≤ w.length := by
      let S : Finset (Fin 9) := w.support.toFinset
      have haS : a ∈ S := List.mem_toFinset.mpr w.start_mem_support
      have hclosed : ∀ u ∈ S, ∀ v : Fin 9, (SimpleGraph.cycleGraph 9).Adj u v → v ∈ S := by
        intro u hu v huv
        have hu_supp : u ∈ w.support := List.mem_toFinset.mp hu
        let w' := w.rotate u hu_supp
        have hw'_cyc : w'.IsCycle := hw.rotate hu_supp
        have hlen3 : 3 ≤ w'.length := hw'_cyc.three_le_length
        cases hw'eq : w' with
        | nil => exact (hw'_cyc.ne_nil hw'eq).elim
        | @cons _ b _ h1 p =>
          cases hpeq : p.reverse with
          | nil =>
            have hp0 : p.length = 0 := by rw [← Walk.length_reverse, hpeq]; rfl
            have := congrArg Walk.length hw'eq
            simp [hp0] at this; omega
          | @cons _ c _ h2 q =>
            have hbc : b ≠ c := by
              intro hbc_eq
              subst hbc_eq
              have hnodup := hw'_cyc.edges_nodup
              rw [hw'eq, Walk.edges_cons, List.nodup_cons] at hnodup
              have hmem : s(u, b) ∈ p.edges := by
                have hrev : s(u, b) ∈ p.reverse.edges := by rw [hpeq, Walk.edges_cons]; simp
                rw [Walk.edges_reverse, List.mem_reverse] at hrev
                exact hrev
              exact hnodup.1 hmem
            have hbS : b ∈ S := by
              rw [List.mem_toFinset]
              have hb' : b ∈ w'.support := by rw [hw'eq]; simp
              exact (Walk.mem_support_rotate_iff w u hu_supp).mp hb'
            have hcS : c ∈ S := by
              rw [List.mem_toFinset]
              have hc_p : c ∈ p.support := by
                have : c ∈ p.reverse.support := by rw [hpeq]; simp
                rwa [Walk.support_reverse, List.mem_reverse] at this
              have hc' : c ∈ w'.support := by rw [hw'eq]; exact List.mem_cons_of_mem _ hc_p
              exact (Walk.mem_support_rotate_iff w u hu_supp).mp hc'
            have hdeg_u : (SimpleGraph.cycleGraph 9).degree u = 2 :=
              (by decide : ∀ k : Fin 9, (SimpleGraph.cycleGraph 9).degree k = 2) u
            have hNu := neighborFinset_eq_pair_of_deg_two hdeg_u h1 h2 hbc
            have hvmem : v ∈ (SimpleGraph.cycleGraph 9).neighborFinset u :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
            rw [hNu] at hvmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
            rcases hvmem with rfl | rfl
            · exact hbS
            · exact hcS
      -- Every vertex in Fin 9 is reachable from a by stepping +1 in cycleGraph 9
      have hstep1 : ∀ u ∈ S, u + 1 ∈ S := fun u hu =>
        hclosed u hu (u + 1) (by
          rw [SimpleGraph.cycleGraph_adj]; right
          exact (by decide : ∀ k : Fin 9, (k + 1) - k = 1) u)
      have hstepk : ∀ (k : ℕ), a + Fin.ofNat 9 k ∈ S := by
        intro k
        induction k with
        | zero => simpa using haS
        | succ k ih =>
          have hadd : a + Fin.ofNat 9 (k + 1) = (a + Fin.ofNat 9 k) + 1 := by
            ext; simp [Fin.val_add]; omega
          rw [hadd]; exact hstep1 _ ih
      have hSuniv : S = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hx := hstepk (x - a).val
        have hcast : Fin.ofNat 9 (x - a).val = x - a := by
          ext; simp
        rw [hcast, add_sub_cancel] at hx
        exact hx
      have hScard : S.card = 9 := by rw [hSuniv]; decide
      have hle_tail : S.card ≤ w.support.tail.length := by
        have hsub : S ⊆ w.support.tail.toFinset := by
          intro x hx
          rw [List.mem_toFinset] at hx ⊢
          cases hweq : w with
          | nil => exact (hw.ne_nil hweq).elim
          | cons hadj p =>
            rw [hweq] at hx
            rw [Walk.support_cons] at hx ⊢
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact p.end_mem_support
            · exact hx'
        calc S.card ≤ w.support.tail.toFinset.card := Finset.card_le_card hsub
          _ ≤ w.support.tail.length := List.toFinset_card_le _
      have hlen_tail : w.support.tail.length = w.length := by
        rw [List.length_tail, Walk.length_support]; omega
      omega
    exact Nat.cast_le.mpr hlen

/-- **Conjecture 5.5 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
    There is no finite connected well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) = 8`. -/
theorem no_wellVECovered_girth_8 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hg : G.egirth = 8) :
    ¬IsWellVECovered G := by
  intro hwvc
  obtain ⟨e⟩ := wellVECovered_girth_ge_eight_iso_cycleGraph9 hconn hdeg (by rw [hg]) hwvc
  have heg : G.egirth = (SimpleGraph.cycleGraph 9).egirth := e.egirth_eq
  rw [hg, cycleGraph9_egirth] at heg
  exact (by decide : (8 : ℕ∞) ≠ 9) heg

/-- **Theorem 3.2 reproved:** No connected well-ve-covered graph with `δ(G) ≥ 2` has `g(G) ≥ 10`. -/
theorem no_wellVECovered_girth_ge_10 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hg : (10 : ℕ∞) ≤ G.egirth) :
    ¬IsWellVECovered G := by
  intro hwvc
  obtain ⟨e⟩ := wellVECovered_girth_ge_eight_iso_cycleGraph9 hconn hdeg
    (hg.trans' (by decide)) hwvc
  have heg : G.egirth = (SimpleGraph.cycleGraph 9).egirth := e.egirth_eq
  rw [heg, cycleGraph9_egirth] at hg
  exact (by decide : ¬((10 : ℕ∞) ≤ 9)) hg

/-- **Theorem 3.9 reproved:** No connected well-ve-covered graph with `δ(G) ≥ 3` has `g(G) ≥ 8`. -/
theorem no_wellVECovered_delta3_girth_ge_8 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hg : (8 : ℕ∞) ≤ G.egirth) :
    ¬IsWellVECovered G := by
  intro hwvc
  have hiso := wellVECovered_girth_ge_eight_iso_cycleGraph9 hconn
    (fun v => by have := hdeg v; omega) hg hwvc
  obtain ⟨v₀⟩ := hconn.nonempty
  have h2 := degree_eq_two_of_iso_cycleGraph9 hiso v₀
  have h3 := hdeg v₀
  omega

/-- `C_9` (`cycleGraph 9`) is well-ve-dominated (every minimal ve-dominating set has size 3). -/
theorem cycleGraph9_isWellVEDominated : IsWellVEDominated (SimpleGraph.cycleGraph 9) := by
  -- Helper: domination on cycleGraph 9 is distance ≤ 1 in Fin 9
  have hdom_eq : ∀ (x y : Fin 9), x = y ∨ (SimpleGraph.cycleGraph 9).Adj y x ↔
      x = y ∨ x = y - 1 ∨ x = y + 1 := by decide
  have hcard3 : ∀ D : Finset (Fin 9), IsMinVEDom (SimpleGraph.cycleGraph 9) D → D.card = 3 := by
    intro D hD
    -- Lower bound: |D| ≥ 3 (no 2-element subset of C_9 is ve-dominating)
    have hge3 : 3 ≤ D.card := by
      by_contra hlt
      push Not at hlt
      have hex2 : ∃ a b : Fin 9, D ⊆ {a, b} := by
        rcases Nat.lt_succ_iff.mp hlt with hle2
        by_cases h0 : D = ∅
        · exact ⟨0, 0, by simp [h0]⟩
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          by_cases h1 : (D.erase a) = ∅
          · refine ⟨a, a, fun x hx => ?_⟩
            by_cases hxa : x = a
            · simp [hxa]
            · exact absurd (Finset.mem_erase.mpr ⟨hxa, hx⟩) (by simp [h1])
          · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
            have hcard_ab : ({a, b} : Finset (Fin 9)).card = 2 :=
              Finset.card_pair (Finset.mem_erase.mp hb).1.symm
            have hsub_ab : ({a, b} : Finset (Fin 9)) ⊆ D := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact ha; exact (Finset.mem_erase.mp hb).2
            have heq : D = {a, b} := (Finset.eq_of_subset_of_card_le hsub_ab (by omega)).symm
            exact ⟨a, b, by rw [heq]⟩
      obtain ⟨a, b, hDsub⟩ := hex2
      have hbad : ∀ x y : Fin 9, ∃ u : Fin 9,
          (u ≠ x ∧ u ≠ x - 1 ∧ u ≠ x + 1 ∧ u ≠ y ∧ u ≠ y - 1 ∧ u ≠ y + 1) ∧
          (u + 1 ≠ x ∧ u + 1 ≠ x - 1 ∧ u + 1 ≠ x + 1 ∧
           u + 1 ≠ y ∧ u + 1 ≠ y - 1 ∧ u + 1 ≠ y + 1) := by decide
      obtain ⟨u, hu1, hu2⟩ := hbad a b
      have hedge : (SimpleGraph.cycleGraph 9).Adj u (u + 1) :=
        (by decide : ∀ k : Fin 9, (SimpleGraph.cycleGraph 9).Adj k (k + 1)) u
      have hnot_dom : ∀ z : Fin 9,
          (z ≠ a ∧ z ≠ a - 1 ∧ z ≠ a + 1 ∧ z ≠ b ∧ z ≠ b - 1 ∧ z ≠ b + 1) →
          ¬IsDominatedBy (SimpleGraph.cycleGraph 9) D z := by
        intro z hz hdom
        have : ∃ d ∈ D, z = d ∨ (SimpleGraph.cycleGraph 9).Adj d z := by
          rcases hdom with hzD | ⟨d, hdD, hadj⟩
          · exact ⟨z, hzD, Or.inl rfl⟩
          · exact ⟨d, hdD, Or.inr hadj⟩
        rcases this with ⟨d, hdD, hd⟩
        rw [hdom_eq] at hd
        have hdab := hDsub hdD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdab
        rcases hdab with rfl | rfl <;> rcases hd with h | h | h <;> simp_all
      rcases hD.1 u (u + 1) hedge with h1 | h2
      · exact hnot_dom u hu1 h1
      · exact hnot_dom (u + 1) hu2 h2
    -- Upper bound: |D| ≤ 3 (every 4 distinct vertices in C_9 contain a redundant vertex!)
    have hle3 : D.card ≤ 3 := by
      by_contra hgt
      push Not at hgt
      -- Extract 4 distinct elements a, b, c, d ∈ D
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (D.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega : 0 < ((D.erase a).erase b).card)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
          0 < (((D.erase a).erase b).erase c).card)
      have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbD : b ∈ D := (Finset.mem_erase.mp hb).2
      have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc).1
      have hc_ne_a : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcD : c ∈ D := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hd_ne_c : d ≠ c := (Finset.mem_erase.mp hd).1
      have hd_ne_b : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hd_ne_a : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
      -- Shift by -a: for any 3 distinct nonzero offsets b', c', d' : Fin 9, one of {0, b', c', d'}
      -- has all 4 edges touching its closed neighborhood already ve-dominated by the other three!
      let near (p q : Fin 9) : Bool := (p == q) || (p == q - 1) || (p == q + 1)
      let cov3 (x y₁ y₂ y₃ : Fin 9) : Bool :=
        [x - 2, x - 1, x, x + 1].all fun u =>
          near u y₁ || near u y₂ || near u y₃ ||
          near (u + 1) y₁ || near (u + 1) y₂ || near (u + 1) y₃
      have hred : ∀ b' c' d' : Fin 9,
          b' ≠ 0 → c' ≠ 0 → d' ≠ 0 → c' ≠ b' → d' ≠ b' → d' ≠ c' →
          cov3 0 b' c' d' = true ∨ cov3 b' 0 c' d' = true ∨
          cov3 c' 0 b' d' = true ∨ cov3 d' 0 b' c' = true := by decide
      have hspec := hred (b - a) (c - a) (d - a)
        (sub_ne_zero.mpr hb_ne_a) (sub_ne_zero.mpr hc_ne_a) (sub_ne_zero.mpr hd_ne_a)
        (by intro h; exact hc_ne_b (sub_left_inj.mp h))
        (by intro h; exact hd_ne_b (sub_left_inj.mp h))
        (by intro h; exact hd_ne_c (sub_left_inj.mp h))
      -- Helper: if cov3 (x - a) (y₁ - a) (y₂ - a) (y₃ - a) = true with x ∈ D and y₁,y₂,y₃ ∈ D \ {x},
      -- then D.erase x is STILL ve-dominating, contradicting minimality of D!
      have hkill : ∀ (x y₁ y₂ y₃ : Fin 9), x ∈ D → y₁ ∈ D → y₂ ∈ D → y₃ ∈ D →
          y₁ ≠ x → y₂ ≠ x → y₃ ≠ x →
          cov3 (x - a) (y₁ - a) (y₂ - a) (y₃ - a) = true → False := by
        intro x y₁ y₂ y₃ hxD hy₁D hy₂D hy₃D hy₁x hy₂x hy₃x hcov
        apply hD.2 (D.erase x) (Finset.erase_ssubset hxD)
        intro u v huv
        have hnear_shift : ∀ p q r : Fin 9, near (p - r) (q - r) = true →
            p = q ∨ p = q - 1 ∨ p = q + 1 := by decide
        have hdom_from : ∀ z w : Fin 9, w ∈ D.erase x → near (z - a) (w - a) = true →
            IsDominatedBy (SimpleGraph.cycleGraph 9) (D.erase x) z := by
          intro z w hw hnear
          have hz : z = w ∨ z = w - 1 ∨ z = w + 1 := hnear_shift z w a hnear
          have hdz : z = w ∨ (SimpleGraph.cycleGraph 9).Adj w z := (hdom_eq z w).mpr hz
          rcases hdz with rfl | hadj
          · exact Or.inl hw
          · exact Or.inr ⟨w, hw, hadj⟩
        have hmem_shift : ∀ w p r : Fin 9, w ∈ [p - 2, p - 1, p, p + 1] →
            w - r ∈ [(p - r) - 2, (p - r) - 1, p - r, (p - r) + 1] := by decide
        have hadd_shift : ∀ w r : Fin 9, (w - r) + 1 = (w + 1) - r := by decide
        have hcov_edge : ∀ w : Fin 9, w ∈ [x - 2, x - 1, x, x + 1] →
            IsDominatedBy (SimpleGraph.cycleGraph 9) (D.erase x) w ∨
            IsDominatedBy (SimpleGraph.cycleGraph 9) (D.erase x) (w + 1) := by
          intro w hw
          have hall := List.all_eq_true.mp hcov (w - a) (hmem_shift w x a hw)
          rw [hadd_shift w a] at hall
          simp only [Bool.or_eq_true] at hall
          rcases hall with ((((h | h) | h) | h) | h) | h
          · exact Or.inl (hdom_from w y₁ (Finset.mem_erase.mpr ⟨hy₁x, hy₁D⟩) h)
          · exact Or.inl (hdom_from w y₂ (Finset.mem_erase.mpr ⟨hy₂x, hy₂D⟩) h)
          · exact Or.inl (hdom_from w y₃ (Finset.mem_erase.mpr ⟨hy₃x, hy₃D⟩) h)
          · exact Or.inr (hdom_from (w + 1) y₁ (Finset.mem_erase.mpr ⟨hy₁x, hy₁D⟩) h)
          · exact Or.inr (hdom_from (w + 1) y₂ (Finset.mem_erase.mpr ⟨hy₂x, hy₂D⟩) h)
          · exact Or.inr (hdom_from (w + 1) y₃ (Finset.mem_erase.mpr ⟨hy₃x, hy₃D⟩) h)
        have hdom_or : ∀ z : Fin 9, IsDominatedBy (SimpleGraph.cycleGraph 9) D z →
            IsDominatedBy (SimpleGraph.cycleGraph 9) (D.erase x) z ∨
            (z = x ∨ z = x - 1 ∨ z = x + 1) := by
          intro z hz
          rcases hz with hzD | ⟨d', hd'D, hadj⟩
          · by_cases hzx : z = x
            · exact Or.inr (Or.inl hzx)
            · exact Or.inl (Or.inl (Finset.mem_erase.mpr ⟨hzx, hzD⟩))
          · by_cases hd'x : d' = x
            · subst hd'x; exact Or.inr ((hdom_eq z d').mp (Or.inr hadj))
            · exact Or.inl (Or.inr ⟨d', Finset.mem_erase.mpr ⟨hd'x, hd'D⟩, hadj⟩)
        have huv_eq : ∀ p q : Fin 9, (SimpleGraph.cycleGraph 9).Adj p q →
            q = p + 1 ∨ p = q + 1 := by decide
        have hwin_left : ∀ p q : Fin 9, (p = q ∨ p = q - 1 ∨ p = q + 1) →
            p ∈ [q - 2, q - 1, q, q + 1] := by decide
        have hwin_right : ∀ p q : Fin 9, (p + 1 = q ∨ p + 1 = q - 1 ∨ p + 1 = q + 1) →
            p ∈ [q - 2, q - 1, q, q + 1] := by decide
        rcases hD.1 u v huv with huD | hvD
        · rcases hdom_or u huD with hu' | hux
          · exact Or.inl hu'
          · rcases huv_eq u v huv with rfl | rfl
            · exact hcov_edge u (hwin_left u x hux)
            · rw [or_comm]; exact hcov_edge v (hwin_right v x hux)
        · rcases hdom_or v hvD with hv' | hvx
          · exact Or.inr hv'
          · rcases huv_eq u v huv with rfl | rfl
            · exact hcov_edge u (hwin_right u x hvx)
            · rw [or_comm]; exact hcov_edge v (hwin_left v x hvx)
      rcases hspec with h | h | h | h
      · exact hkill a b c d ha hbD hcD hdD hb_ne_a hc_ne_a hd_ne_a (by simpa [sub_self] using h)
      · exact hkill b a c d hbD ha hcD hdD hb_ne_a.symm hc_ne_b hd_ne_b (by simpa [sub_self] using h)
      · exact hkill c a b d hcD ha hbD hdD hc_ne_a.symm hc_ne_b.symm hd_ne_c (by simpa [sub_self] using h)
      · exact hkill d a b c hdD ha hbD hcD hd_ne_a.symm hd_ne_b.symm hd_ne_c.symm (by simpa [sub_self] using h)
    omega
  intro D₁ D₂ h₁ h₂
  rw [hcard3 D₁ h₁, hcard3 D₂ h₂]

/-- `C_9` (`cycleGraph 9`) is well-ve-covered. -/
theorem cycleGraph9_isWellVECovered : IsWellVECovered (SimpleGraph.cycleGraph 9) :=
  isWellVEDominated_imp_isWellVECovered cycleGraph9_isWellVEDominated

/-- **If-and-only-if characterization at girth ≥ 8:**
    A finite connected graph `G` with `δ(G) ≥ 2` satisfies `8 ≤ G.egirth ∧ IsWellVECovered G`
    if and only if `G ≃g SimpleGraph.cycleGraph 9`. -/
theorem wellVECovered_girth_ge_eight_iff_iso_cycleGraph9 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ((8 : ℕ∞) ≤ G.egirth ∧ IsWellVECovered G) ↔ Nonempty (G ≃g SimpleGraph.cycleGraph 9) := by
  constructor
  · rintro ⟨hg, hwvc⟩
    exact wellVECovered_girth_ge_eight_iso_cycleGraph9 hconn hdeg hg hwvc
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · rw [e.egirth_eq, cycleGraph9_egirth]; decide
    · -- Transport well-ve-coveredness backwards from cycleGraph 9 along e
      have hdom_iff : ∀ (S : Finset V) (x : Fin 9),
          IsDominatedBy (SimpleGraph.cycleGraph 9) (S.map e.toEquiv.toEmbedding) x ↔
          IsDominatedBy G S (e.symm x) := by
        intro S x
        simp only [IsDominatedBy, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨d, ⟨y, hy, rfl⟩, hadj⟩)
          · left; simpa using hy
          · right; refine ⟨y, hy, ?_⟩
            have : (SimpleGraph.cycleGraph 9).Adj (e y) (e (e.symm x)) := by simpa using hadj
            exact e.map_rel_iff.mp this
        · rintro (hx | ⟨y, hy, hadj⟩)
          · left; exact ⟨e.symm x, hx, by simp⟩
          · right; refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
            have : (SimpleGraph.cycleGraph 9).Adj (e y) (e (e.symm x)) := e.map_rel_iff.mpr hadj
            simpa using this
      have htr : ∀ D : Finset V, IsMinIndepVEDom G D →
          IsMinIndepVEDom (SimpleGraph.cycleGraph 9) (D.map e.toEquiv.toEmbedding) := by
        intro D hD
        rw [isMinIndepVEDom_iff_indep_and_minVEDom] at hD ⊢
        refine ⟨?_, fun u v huv => ?_, fun D' hss hve' => ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
          exact hD.1 a ha b hb (e.map_rel_iff.mp hxy)
        · have huv' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
          rw [hdom_iff, hdom_iff]
          exact hD.2.1 _ _ huv'
        · let S' : Finset V := D'.map e.symm.toEquiv.toEmbedding
          have hS'map : S'.map e.toEquiv.toEmbedding = D' := by
            ext x; simp only [S', Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
            · intro hx; exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
          have hS'ss : S' ⊂ D := by
            rw [Finset.ssubset_iff_subset_ne]
            constructor
            · intro v hv
              rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
              rcases Finset.mem_map.mp (hss.subset hy) with ⟨z, hz, hz_eq⟩
              have : z = e.symm y := by rw [← hz_eq]; simp
              exact this ▸ hz
            · intro heq; apply hss.ne; rw [← hS'map, heq]
          apply hD.2.2 S' hS'ss
          intro u v huv
          have h := hve' (e u) (e v) (e.map_rel_iff.mpr huv)
          rw [← hS'map, hdom_iff, hdom_iff] at h
          simpa using h
      intro D₁ D₂ h₁ h₂
      have hc := cycleGraph9_isWellVECovered _ _ (htr D₁ h₁) (htr D₂ h₂)
      simpa using hc

/-- **Corollary for proper well-ve-covered graphs:**
    Every connected proper well-ve-covered graph with `δ(G) ≥ 2` has girth `≤ 7`
    (improving the bound `≤ 8` of Corollary 5.3 in arXiv:2612.08962v1). -/
theorem proper_wellVECovered_girth_le_7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hprop : IsProperWellVECovered G) :
    ¬((8 : ℕ∞) ≤ G.egirth) := by
  intro hg8
  obtain ⟨e⟩ := wellVECovered_girth_ge_eight_iso_cycleGraph9 hconn hdeg hg8 hprop.1
  apply hprop.2
  -- Transport well-ve-domination across the graph isomorphism e : G ≃g cycleGraph 9
  intro D₁ D₂ h₁ h₂
  have htr : ∀ D : Finset V, IsMinVEDom G D → IsMinVEDom (SimpleGraph.cycleGraph 9) (D.map e.toEquiv.toEmbedding) := by
    intro D hD
    have hdom_iff : ∀ (S : Finset V) (x : Fin 9),
        IsDominatedBy (SimpleGraph.cycleGraph 9) (S.map e.toEquiv.toEmbedding) x ↔
        IsDominatedBy G S (e.symm x) := by
      intro S x
      simp only [IsDominatedBy, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨d, ⟨y, hy, rfl⟩, hadj⟩)
        · left; simpa using hy
        · right; refine ⟨y, hy, ?_⟩
          have : (SimpleGraph.cycleGraph 9).Adj (e y) (e (e.symm x)) := by simpa using hadj
          exact e.map_rel_iff.mp this
      · rintro (hx | ⟨y, hy, hadj⟩)
        · left; exact ⟨e.symm x, hx, by simp⟩
        · right; refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
          have : (SimpleGraph.cycleGraph 9).Adj (e y) (e (e.symm x)) := e.map_rel_iff.mpr hadj
          simpa using this
    refine ⟨fun u v huv => ?_, fun D' hss hve' => ?_⟩
    · have huv' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
      rw [hdom_iff, hdom_iff]
      exact hD.1 _ _ huv'
    · let S' : Finset V := D'.map e.symm.toEquiv.toEmbedding
      have hS'map : S'.map e.toEquiv.toEmbedding = D' := by
        ext x
        simp only [S', Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
      have hS'ss : S' ⊂ D := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro v hv
          simp only [S', Finset.mem_map, Equiv.toEmbedding_apply] at hv
          rcases hv with ⟨y, hy, rfl⟩
          have hy' := hss.subset hy
          simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hy'
          rcases hy' with ⟨z, hz, hz_eq⟩
          have : z = e.symm y := by rw [← hz_eq]; simp
          exact this ▸ hz
        · intro heq
          apply hss.ne
          rw [← hS'map, heq]
      apply hD.2 S' hS'ss
      intro u v huv
      have huv' : (SimpleGraph.cycleGraph 9).Adj (e u) (e v) := e.map_rel_iff.mpr huv
      have h := hve' (e u) (e v) huv'
      rw [← hS'map, hdom_iff, hdom_iff] at h
      simpa using h
  have hc := cycleGraph9_isWellVEDominated _ _ (htr D₁ h₁) (htr D₂ h₂)
  simpa using hc

end MainGirthEight

end WellVECovered
