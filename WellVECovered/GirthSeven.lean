import WellVECovered.EfficientDom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Nonexistence of Efficient Dominating Sets at Girth ≥ 7 (δ ≥ 3)

This file proves **Theorem 1.3** (`no_girth_7_efficient_dom`, with connected core
`no_connected_girth_7_efficient_dom`), completely eliminating the efficiently dominable regime of
**Conjecture 5.6** (`conj:no-girth-seven`) of Büyükçolak and Kuenzel (arXiv:2612.08962v1, Dec 2026):
no finite nonempty well-ve-covered graph `G` with `δ(G) ≥ 3` and `g(G) ≥ 7` admits an efficient
dominating set—with no upper bound on `Δ(G)`, no regularity hypothesis, and no connectivity assumption.

The proof proceeds through the following intermediate structural propositions:
* **Proposition 4.2 (`exists_deg_three_center_g7`, `no_delta_ge_4_girth_7_efficient_dom`):**
  `D` contains a vertex of degree `3`; in particular, `δ(G) ≥ 4` is impossible.
* **Proposition 4.6 (`quotient_complete_g7`, `quotient_unique_edge_g7`, `deg_three_density_g7`,
  `moore_block_identities_g7`, `moore_cauchy_schwarz_g7`, `D3_card_bounds_g7`):**
  Every `a ∈ V \ D` hits at least `2` degree-3 blocks; when `G` is connected, `G / D ≅ K_{|D|}`,
  `|D_3| ≥ 7`, `2 deg(d) ≤ |D_3|` for `d ∈ D \ D_3`, and the exact Moore sum and
  Moore–Cauchy–Schwarz bound `|D|^2 (|D| - 1) ≤ |V \ D|^2` hold.
* **Lemma 4.7 & Proposition 4.8 (`empty_Aa_star_lower_bound`, `no_max_deg_le_4_girth_7_efficient_dom`,
  `no_regular_girth_7_efficient_dom`):**
  Empty `A_a^*(z)` forces `|E_z ∩ D_3| ≥ 2(deg(d) - 1)` (hence `deg(z) ≥ 5`), ruling out `Δ(G) ≤ 4`
  and all `r`-regular graphs (`r ≥ 3`).
* **Propositions 4.11–4.13 (`deg4_center_forces_k_ge_11`, `no_triangle_free_4_regular_9`,
  `case_t_eq_zero_g7`, `case_t_eq_one_g7`, `case_t_ge_two_g7`):**
  Splitting on `t = |D \ D_3| ∈ {0, 1, ≥ 2}` eliminates all connected instances (`no_connected_girth_7_efficient_dom`),
  and restricting to a connected component drops connectivity (`no_girth_7_efficient_dom`).
-/

open SimpleGraph Finset

namespace WellVECovered

variable {V : Type*} [Fintype V] [DecidableEq V]

section Helpers

variable {G : SimpleGraph V}

/-- If `G.degree v = 3` and `a, b, c` are three pairwise distinct neighbors of `v`,
    then `N(v) = {a, b, c}`. -/
lemma neighborFinset_eq_triple_of_deg_three [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr ha
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hb
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hc
  have hcard : (G.neighborFinset v).card ≤ ({a, b, c} : Finset V).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg,
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Given a center `d ∈ D` and `a ∈ C_d` in an efficient dominating set with `g ≥ 4` and `δ ≥ 3`,
    `a` has at least two distinct neighbors outside `N[d]`, lying in distinct blocks `C_e ≠ C_d`. -/
lemma exists_two_outside_blocks [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : ∀ v : V, 3 ≤ G.degree v)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d a : V} (hdD : d ∈ D) (hda : G.Adj d a) :
    ∃ e₁ ∈ D, ∃ e₂ ∈ D, e₁ ≠ d ∧ e₂ ≠ d ∧ e₁ ≠ e₂ ∧
      ∃ x₁ x₂, G.Adj e₁ x₁ ∧ G.Adj e₂ x₂ ∧ G.Adj a x₁ ∧ G.Adj a x₂ := by
  have hcard : 2 ≤ ((G.neighborFinset a).erase d).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hda.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg a; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset a).erase d).card)
  have hx₁d : x₁ ≠ d := (Finset.mem_erase.mp hx₁).1
  have hax₁ : G.Adj a x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₁).2
  have hx₂d : x₂ ≠ d := (Finset.mem_erase.mp hx₂).1
  have hax₂ : G.Adj a x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₂).2
  have get_center : ∀ x, x ≠ d → G.Adj a x → ∃ e ∈ D, e ≠ d ∧ G.Adj e x := by
    intro x hxd hax
    obtain ⟨e, heD, hx_or, _⟩ := efficientDom_exists_center heff x
    rcases hx_or with hxe | hex
    · exfalso
      have haD : a ∉ D := fun h => heff.1 d hdD a h hda
      have hed := heff.2.2 a haD d hdD e heD hda (hxe ▸ hax.symm)
      exact hxd (hxe.trans hed.symm)
    · refine ⟨e, heD, fun hed => ?_, hex⟩
      subst hed
      exact no_cycle3 (hg.trans' (by decide)) hda hax hex.symm
  obtain ⟨e₁, he₁D, he₁d, he₁x₁⟩ := get_center x₁ hx₁d hax₁
  obtain ⟨e₂, he₂D, he₂d, he₂x₂⟩ := get_center x₂ hx₂d hax₂
  have he12 : e₁ ≠ e₂ := by
    intro heq; subst heq
    exact hx12 (efficientDom_block_at_most_one_edge hg heff hdD he₁D he₁d.symm
      hda hda he₁x₁ he₂x₂ hax₁ hax₂).2
  exact ⟨e₁, he₁D, e₂, he₂D, he₁d, he₂d, he12, x₁, x₂, he₁x₁, he₂x₂, hax₁, hax₂⟩

/-- Given a center `d ∈ D` and `a ∈ C_d`, pick one neighbor `x ∈ C_e` (`e ∈ D \ {d}`). -/
lemma exists_outside_block [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : ∀ v : V, 3 ≤ G.degree v)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d a : V} (hdD : d ∈ D) (hda : G.Adj d a) :
    ∃ e ∈ D, e ≠ d ∧ ∃ x, G.Adj e x ∧ G.Adj a x := by
  obtain ⟨e₁, he₁D, _, _, he₁d, _, _, x₁, _, he₁x₁, _, hax₁, _⟩ :=
    exists_two_outside_blocks hg hdeg heff hdD hda
  exact ⟨e₁, he₁D, he₁d, x₁, he₁x₁, hax₁⟩

omit [Fintype V] in
/-- Given distinct `a, b ∈ C_d` with `a ~ x ∈ C_e` and `b ~ y ∈ C_f`, we have `e ≠ f` and `¬G.Adj x y`. -/
lemma outside_blocks_distinct_and_nonadj
    (hg : (7 : ℕ∞) ≤ G.egirth) {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a b x y : V} (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x) (hfy : G.Adj f y) (hby : G.Adj b y) :
    e ≠ f ∧ ¬G.Adj x y := by
  have hef : e ≠ f := by
    intro heq; subst heq
    exact hab (efficientDom_block_at_most_one_edge hg heff hdD heD hde hda hdb hex hfy hax hby).1
  have hxy : ¬G.Adj x y := by
    intro hadj
    exact no_cycle5 (hg.trans' (by decide)) hda hax hadj hby.symm hdb.symm
      (efficientDom_closed_disjoint heff hdD heD hde (Or.inl rfl) (Or.inr hex))
      (efficientDom_closed_disjoint heff hdD hfD hdf (Or.inl rfl) (Or.inr hfy))
      (efficientDom_closed_disjoint heff hdD hfD hdf (Or.inr hda) (Or.inr hfy))
      hab
      (efficientDom_closed_disjoint heff heD hdD hde.symm (Or.inr hex) (Or.inr hdb))
  exact ⟨hef, hxy⟩

end Helpers

/-! ### Section 1: Three-Center Exchange and Proposition 4.2 -/

section ThreeCenterExchange

variable {G : SimpleGraph V}

/-- **Three-Center Exchange Lemma at Girth ≥ 7:**
    For distinct centers `d, e, f ∈ D`, distinct `a, b ∈ C_d`, `x ∈ C_e` (`a ~ x`), `y ∈ C_f` (`b ~ y`),
    and a valid pair `(z, w) ∈ (C_e \ {x}) × (C_f \ {y})` with `¬G.Adj z w`, `¬G.Adj x w`, `¬G.Adj y z`
    covering any `C_e--C_f` edge on `{x, y, z, w}`, there exists a blocked center `h ∈ D \ {d, e, f}`
    of **degree 3** with `C_h = {t, u, v}` pairwise distinct, `(G.Adj a t ∨ G.Adj b t)`, `G.Adj z u`,
    and `G.Adj w v`. -/
lemma three_center_exchange_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a b x y z w : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x)
    (hfy : G.Adj f y) (hby : G.Adj b y)
    (hez : G.Adj e z) (hzx : z ≠ x)
    (hfw : G.Adj f w) (hwy : w ≠ y)
    (hzw_not : ¬G.Adj z w) (hxw_not : ¬G.Adj x w) (hyz_not : ¬G.Adj y z)
    (hcov_ef : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w) :
    ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
      ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
        t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ (G.Adj a t ∨ G.Adj b t) ∧ G.Adj z u ∧ G.Adj w v := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  have hd_e := fun u v hu hv => efficientDom_closed_disjoint heff hdD heD hde (x := u) (y := v) hu hv
  have hd_f := fun u v hu hv => efficientDom_closed_disjoint heff hdD hfD hdf (x := u) (y := v) hu hv
  have he_f := fun u v hu hv => efficientDom_closed_disjoint heff heD hfD hef (x := u) (y := v) hu hv
  let U : Finset V := {d, e, f}
  let T : Finset V := {a, b, z, w}
  let S : Finset V := (D \ U) ∪ T
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact hdD; exact heD; exact hfD
  have hUcard : U.card = 3 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [hde, hdf]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by
          simp [hab, hd_e a z (Or.inr hda) (Or.inr hez), hd_f a w (Or.inr hda) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by
          simp [hd_e b z (Or.inr hdb) (Or.inr hez), hd_f b w (Or.inr hdb) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by simp [he_f z w (Or.inr hez) (Or.inr hfw)]),
      Finset.card_singleton]
  have hTind : IsIndep G T := by
    have hno_ab := efficientDom_block_indep (hg.trans' (by decide)) heff hda hdb
    have hno_az : ¬G.Adj a z := fun h => hzx
      (efficientDom_block_at_most_one_edge hg heff hdD heD hde hda hda hez hex h hax).2
    have hno_aw : ¬G.Adj a w := fun h => hab
      (efficientDom_block_at_most_one_edge hg heff hdD hfD hdf hda hdb hfw hfy h hby).1
    have hno_bz : ¬G.Adj b z := fun h => hab
      (efficientDom_block_at_most_one_edge hg heff hdD heD hde hda hdb hex hez hax h).1
    have hno_bw : ¬G.Adj b w := fun h => hwy
      (efficientDom_block_at_most_one_edge hg heff hdD hfD hdf hdb hdb hfw hfy h hby).2
    intro u hu v hv huv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.ne_of_adj huv rfl
      | exact hno_ab huv | exact hno_ab huv.symm
      | exact hno_az huv | exact hno_az huv.symm
      | exact hno_aw huv | exact hno_aw huv.symm
      | exact hno_bz huv | exact hno_bz huv.symm
      | exact hno_bw huv | exact hno_bw huv.symm
      | exact hzw_not huv | exact hzw_not huv.symm
  have hno_DT : ∀ h ∈ D \ U, ∀ s ∈ T, ¬G.Adj h s := by
    intro h hh s hs hadj
    have hhD := (Finset.mem_sdiff.mp hh).1
    have hhU := (Finset.mem_sdiff.mp hh).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact efficientDom_closed_disjoint heff hhD hdD hhU.1 (Or.inr hadj) (Or.inr hda) rfl
    · exact efficientDom_closed_disjoint heff hhD hdD hhU.1 (Or.inr hadj) (Or.inr hdb) rfl
    · exact efficientDom_closed_disjoint heff hhD heD hhU.2.1 (Or.inr hadj) (Or.inr hez) rfl
    · exact efficientDom_closed_disjoint heff hhD hfD hhU.2.2 (Or.inr hadj) (Or.inr hfw) rfl
  have hdisj_DT : Disjoint (D \ U) T := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    have hvD := (Finset.mem_sdiff.mp hv).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with h | h | h | h
    · rw [h] at hvD; exact heff.1 d hdD a hvD hda
    · rw [h] at hvD; exact heff.1 d hdD b hvD hdb
    · rw [h] at hvD; exact heff.1 e heD z hvD hez
    · rw [h] at hvD; exact heff.1 f hfD w hvD hfw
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
        (G.Adj d q ∧ q ≠ a ∧ q ≠ b) ∨
        (G.Adj e q ∧ q ≠ x ∧ q ≠ z) ∨
        (G.Adj f q ∧ q ≠ y ∧ q ≠ w) := by
      intro q hq
      obtain ⟨h, hhD, hq_or, _⟩ := efficientDom_exists_center heff q
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hhU
        rcases hhU with hhd' | hhe' | hhf'
        · rw [hhd'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [T]), hda.symm⟩)).elim
          · exact Or.inl ⟨hadj,
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h']))),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩
        · rw [hhe'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨z, Finset.mem_union_right _ (by simp [T]), hez.symm⟩)).elim
          · exact Or.inr (Or.inl ⟨hadj,
              fun h' => hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [T]), h' ▸ hax⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩)
        · rw [hhf'] at hq_or
          rcases hq_or with rfl | hadj
          · exact (hq (Or.inr ⟨w, Finset.mem_union_right _ (by simp [T]), hfw.symm⟩)).elim
          · exact Or.inr (Or.inr ⟨hadj,
              fun h' => hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [T]), h' ▸ hby⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩)
      · exfalso
        have hhS : h ∈ S := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hq_or with rfl | hadj
        · exact hq (Or.inl hhS)
        · exact hq (Or.inr ⟨h, hhS, hadj⟩)
    rcases hloc u hu with ⟨hdu, hua, hub⟩ | ⟨heu, hux, huz⟩ | ⟨hfu, huy, huw⟩ <;>
      rcases hloc v hv with ⟨hdv, hva, hvb⟩ | ⟨hev, hvx, hvz⟩ | ⟨hfv, hvy, hvw⟩
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hdu hdv huv
    · exact hua (efficientDom_block_at_most_one_edge hg heff hdD heD hde hdu hda hev hex huv hax).1
    · exact hub (efficientDom_block_at_most_one_edge hg heff hdD hfD hdf hdu hdb hfv hfy huv hby).1
    · exact hva (efficientDom_block_at_most_one_edge hg heff hdD heD hde hdv hda heu hex huv.symm hax).1
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff heu hev huv
    · rcases hcov_ef u v heu hfv huv with h | h | h | h
      · exact hux h
      · exact huz h
      · exact hvy h
      · exact hvw h
    · exact hvb (efficientDom_block_at_most_one_edge hg heff hdD hfD hdf hdv hdb hfu hfy huv.symm hby).1
    · rcases hcov_ef v u hev hfu huv.symm with h | h | h | h
      · exact hvx h
      · exact hvz h
      · exact huy h
      · exact huw h
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hfu hfv huv
  -- Private neighbors for all 4 vertices of T: x for a, y for b, e for z, f for w
  have hT_priv : ∀ s ∈ T, (privNbrs G S s).Nonempty := by
    intro s hsT
    have hsS : s ∈ S := Finset.mem_union_right _ hsT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
    rcases hsT with hsa | hsb | hsz | hsw
    · rw [hsa] at hsS ⊢
      refine ⟨x, (mem_privNbrs_iff_not_dom hSind hsS).mpr ⟨hax, ?_⟩⟩
      rintro (hx | ⟨d', hd', hd'x⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hx) with hxD | hxT
        · exact heff.1 e heD x (Finset.mem_sdiff.mp hxD).1 hex
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with h | h | h | h
          · exact hd_e a x (Or.inr hda) (Or.inr hex) h.symm
          · exact hd_e b x (Or.inr hdb) (Or.inr hex) h.symm
          · exact hzx h.symm
          · exact he_f x w (Or.inr hex) (Or.inr hfw) h
      · have hd'ne : d' ≠ a := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 heD
            (by have hU := (Finset.mem_sdiff.mp hd'D).2; simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hU; exact hU.2.1)
            (Or.inr hd'x) (Or.inr hex) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h | h | h | h
          · exact hd'ne h
          · rw [h] at hd'x; exact hab (efficientDom_block_at_most_one_edge hg heff hdD heD hde hda hdb hex hex hax hd'x).1
          · rw [h] at hd'x; exact efficientDom_block_indep (hg.trans' (by decide)) heff hez hex hd'x
          · rw [h] at hd'x; exact hxw_not hd'x.symm
    · rw [hsb] at hsS ⊢
      refine ⟨y, (mem_privNbrs_iff_not_dom hSind hsS).mpr ⟨hby, ?_⟩⟩
      rintro (hy | ⟨d', hd', hd'y⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hy) with hyD | hyT
        · exact heff.1 f hfD y (Finset.mem_sdiff.mp hyD).1 hfy
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with h | h | h | h
          · exact hd_f a y (Or.inr hda) (Or.inr hfy) h.symm
          · exact hd_f b y (Or.inr hdb) (Or.inr hfy) h.symm
          · exact he_f z y (Or.inr hez) (Or.inr hfy) h.symm
          · exact hwy h.symm
      · have hd'ne : d' ≠ b := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1 hfD
            (by have hU := (Finset.mem_sdiff.mp hd'D).2; simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hU; exact hU.2.2)
            (Or.inr hd'y) (Or.inr hfy) rfl
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h | h | h | h
          · rw [h] at hd'y; exact hab (efficientDom_block_at_most_one_edge hg heff hdD hfD hdf hda hdb hfy hfy hd'y hby).1
          · exact hd'ne h
          · rw [h] at hd'y; exact hyz_not hd'y.symm
          · rw [h] at hd'y; exact efficientDom_block_indep (hg.trans' (by decide)) heff hfw hfy hd'y
    · rw [hsz] at hsS ⊢
      refine ⟨e, (mem_privNbrs_iff_not_dom hSind hsS).mpr ⟨hez.symm, ?_⟩⟩
      rintro (he | ⟨d', hd', hd'e⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase he) with heD' | heT
        · exact (Finset.mem_sdiff.mp heD').2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with h | h | h | h
          · exact hd_e a e (Or.inr hda) (Or.inl rfl) h.symm
          · exact hd_e b e (Or.inr hdb) (Or.inl rfl) h.symm
          · exact hez.ne h
          · exact he_f e w (Or.inl rfl) (Or.inr hfw) h
      · have hd'ne : d' ≠ z := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 e heD hd'e
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h | h | h | h
          · rw [h] at hd'e; exact hd_e a a (Or.inr hda) (Or.inr hd'e.symm) rfl
          · rw [h] at hd'e; exact hd_e b b (Or.inr hdb) (Or.inr hd'e.symm) rfl
          · exact hd'ne h
          · rw [h] at hd'e; exact he_f w w (Or.inr hd'e.symm) (Or.inr hfw) rfl
    · rw [hsw] at hsS ⊢
      refine ⟨f, (mem_privNbrs_iff_not_dom hSind hsS).mpr ⟨hfw.symm, ?_⟩⟩
      rintro (hf | ⟨d', hd', hd'f⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hf) with hfD' | hfT
        · exact (Finset.mem_sdiff.mp hfD').2 (by simp [U])
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hfT
          rcases hfT with h | h | h | h
          · exact hd_f a f (Or.inr hda) (Or.inl rfl) h.symm
          · exact hd_f b f (Or.inr hdb) (Or.inl rfl) h.symm
          · exact he_f z f (Or.inr hez) (Or.inl rfl) h.symm
          · exact hfw.ne h
      · have hd'ne : d' ≠ w := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
        · exact heff.1 d' (Finset.mem_sdiff.mp hd'D).1 f hfD hd'f
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
          rcases hd'T with h | h | h | h
          · rw [h] at hd'f; exact hd_f a a (Or.inr hda) (Or.inr hd'f.symm) rfl
          · rw [h] at hd'f; exact hd_f b b (Or.inr hdb) (Or.inr hd'f.symm) rfl
          · rw [h] at hd'f; exact he_f z z (Or.inr hez) (Or.inr hd'f.symm) rfl
          · exact hd'ne h
  -- |S| = |D| + 1, so S cannot be minimal; thus some h ∈ D \ U has no private neighbor in S!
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
        rintro (hu | ⟨d', hd', hd'u⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hu) with huD | huT
          · exact heff.1 s (Finset.mem_sdiff.mp hsD).1 u (Finset.mem_sdiff.mp huD).1 hsu
          · exact hno_DT s hsD u huT hsu
        · have hd'ne : d' ≠ s := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'D | hd'T
          · exact efficientDom_closed_disjoint heff (Finset.mem_sdiff.mp hd'D).1
              (Finset.mem_sdiff.mp hsD).1 hd'ne (Or.inr hd'u) (Or.inr hsu) rfl
          · exact hnoT d' hd'T hd'u
      · exact hT_priv s hsT
    have heq := hwvc D S hDmin hSmin
    omega
  obtain ⟨h, hh, hblocked⟩ := hex_blocked
  have hhD := (Finset.mem_sdiff.mp hh).1
  have hhU := (Finset.mem_sdiff.mp hh).2
  simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
  obtain ⟨hhd, hhe, hhf⟩ := hhU
  -- Each of {a, b}, {z}, {w} hits at most ONE vertex of C_h (by ≤ 1 edge between distinct blocks!)
  have ab_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ →
      (G.Adj a u₁ ∨ G.Adj b u₁) → (G.Adj a u₂ ∨ G.Adj b u₂) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact (efficientDom_block_at_most_one_edge hg heff hdD hhD (Ne.symm hhd) hda hda hu₁ hu₂ h1a h2a).2
    · exact (efficientDom_block_at_most_one_edge hg heff hdD hhD (Ne.symm hhd) hda hdb hu₁ hu₂ h1a h2b).2
    · exact (efficientDom_block_at_most_one_edge hg heff hdD hhD (Ne.symm hhd) hdb hda hu₁ hu₂ h1b h2a).2
    · exact (efficientDom_block_at_most_one_edge hg heff hdD hhD (Ne.symm hhd) hdb hdb hu₁ hu₂ h1b h2b).2
  have z_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj z u₁ → G.Adj z u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 =>
      (efficientDom_block_at_most_one_edge hg heff heD hhD (Ne.symm hhe) hez hez hu₁ hu₂ h1 h2).2
  have w_uniq : ∀ u₁ u₂, G.Adj h u₁ → G.Adj h u₂ → G.Adj w u₁ → G.Adj w u₂ → u₁ = u₂ :=
    fun _ _ hu₁ hu₂ h1 h2 =>
      (efficientDom_block_at_most_one_edge hg heff hfD hhD (Ne.symm hhf) hfw hfw hu₁ hu₂ h1 h2).2
  -- Map each u ∈ C_h to a tag in Fin 3: 0 if hit by {a,b}, 1 if hit by z, 2 if hit by w
  have htag_ex : ∀ u ∈ G.neighborFinset h, ∃ k : Fin 3,
      (k = 0 ∧ (G.Adj a u ∨ G.Adj b u)) ∨ (k = 1 ∧ G.Adj z u) ∨ (k = 2 ∧ G.Adj w u) := by
    intro u hu
    obtain ⟨s, hsT, hsu⟩ := hblocked u ((SimpleGraph.mem_neighborFinset G _ _).mp hu)
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
    rcases hsT with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl ⟨rfl, Or.inl hsu⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inr hsu⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, hsu⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, hsu⟩)⟩
  have htag_tot : ∀ u : V, ∃ k : Fin 3,
      u ∈ G.neighborFinset h →
        (k = 0 ∧ (G.Adj a u ∨ G.Adj b u)) ∨ (k = 1 ∧ G.Adj z u) ∨ (k = 2 ∧ G.Adj w u) := by
    intro u
    by_cases hu : u ∈ G.neighborFinset h
    · obtain ⟨k, hk⟩ := htag_ex u hu; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => (hu h').elim⟩
  choose tag htag using htag_tot
  have htag_inj : Set.InjOn tag (G.neighborFinset h) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have ha₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
    have ha₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₂
    rcases htag u₁ hu₁ with ⟨h1, hab1⟩ | ⟨h1, hz1⟩ | ⟨h1, hw1⟩ <;>
      rcases htag u₂ hu₂ with ⟨h2, hab2⟩ | ⟨h2, hz2⟩ | ⟨h2, hw2⟩
    · exact ab_uniq u₁ u₂ ha₁ ha₂ hab1 hab2
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact z_uniq u₁ u₂ ha₁ ha₂ hz1 hz2
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact absurd (h1.symm.trans (heq.trans h2)) (by decide)
    · exact w_uniq u₁ u₂ ha₁ ha₂ hw1 hw2
  -- Therefore |C_h| = |(C_h).image tag| ≤ |Fin 3| = 3; with deg(h) ≥ 3 this gives deg(h) = 3 and image = univ!
  have hcard_le : (G.neighborFinset h).card ≤ 3 := by
    calc (G.neighborFinset h).card = ((G.neighborFinset h).image tag).card :=
          (Finset.card_image_of_injOn htag_inj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := by decide
  have hdeg_h : G.degree h = 3 := by
    have hge := hdeg h
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
    omega
  have him_univ : (G.neighborFinset h).image tag = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn htag_inj, SimpleGraph.card_neighborFinset_eq_degree, hdeg_h]
    decide
  have h0 : (0 : Fin 3) ∈ (G.neighborFinset h).image tag := by rw [him_univ]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ (G.neighborFinset h).image tag := by rw [him_univ]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ (G.neighborFinset h).image tag := by rw [him_univ]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp h0 with ⟨t, ht, htag_t⟩
  rcases Finset.mem_image.mp h1 with ⟨u, hu, htag_u⟩
  rcases Finset.mem_image.mp h2 with ⟨v, hv, htag_v⟩
  have hht := (SimpleGraph.mem_neighborFinset G _ _).mp ht
  have hhu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  have hhv := (SimpleGraph.mem_neighborFinset G _ _).mp hv
  have hab_t : G.Adj a t ∨ G.Adj b t := by
    rcases htag t ht with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact h'
    · exact absurd (htag_t.symm.trans h') (by decide)
    · exact absurd (htag_t.symm.trans h') (by decide)
  have hzu : G.Adj z u := by
    rcases htag u hu with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩
    · exact absurd (htag_u.symm.trans h') (by decide)
    · exact h'
    · exact absurd (htag_u.symm.trans h') (by decide)
  have hwv : G.Adj w v := by
    rcases htag v hv with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd (htag_v.symm.trans h') (by decide)
    · exact absurd (htag_v.symm.trans h') (by decide)
    · exact h'
  have htu : t ≠ u := fun h' => absurd (htag_t.symm.trans ((congrArg tag h').trans htag_u)) (by decide)
  have htv : t ≠ v := fun h' => absurd (htag_t.symm.trans ((congrArg tag h').trans htag_v)) (by decide)
  have huv : u ≠ v := fun h' => absurd (htag_u.symm.trans ((congrArg tag h').trans htag_v)) (by decide)
  exact ⟨h, hhD, hhd, hhe, hhf, hdeg_h, t, u, v, hht, hhu, hhv, htu, htv, huv, hab_t, hzu, hwv⟩

/-- Existence of a valid pair `(z, w)` for `(d, e, f, a, b, x, y)` whenever `δ(G) ≥ 3` and `g(G) ≥ 7`. -/
lemma exists_valid_pair_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : ∀ v : V, 3 ≤ G.degree v)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a b x y : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x) (hfy : G.Adj f y) (hby : G.Adj b y) :
    ∃ z w, G.Adj e z ∧ z ≠ x ∧ G.Adj f w ∧ w ≠ y ∧
      ¬G.Adj z w ∧ ¬G.Adj x w ∧ ¬G.Adj y z ∧
      ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w := by
  have hCe_card : 2 ≤ ((G.neighborFinset e).erase x).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg e; omega
  have hCf_card : 2 ≤ ((G.neighborFinset f).erase y).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg f; omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset e).erase x).card)
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset f).erase y).card)
  have hz₁x := (Finset.mem_erase.mp hz₁).1
  have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁).2
  have hz₂x := (Finset.mem_erase.mp hz₂).1
  have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂).2
  have hw₁y := (Finset.mem_erase.mp hw₁).1
  have hfw₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw₁).2
  have hw₂y := (Finset.mem_erase.mp hw₂).1
  have hfw₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw₂).2
  have hxy_not : ¬G.Adj x y :=
    (outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hdf hda hdb hab hex hax hfy hby).2
  by_cases hex_edge : ∃ u₀ v₀, G.Adj e u₀ ∧ G.Adj f v₀ ∧ G.Adj u₀ v₀
  · rcases hex_edge with ⟨u₀, v₀, heu₀, hfv₀, hu₀v₀⟩
    have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₀ ∧ v = v₀ :=
      fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hfD hef heu heu₀ hfv hfv₀ huv hu₀v₀
    by_cases hu0x : u₀ = x
    · subst u₀
      have hv0y : v₀ ≠ y := fun h => hxy_not (h ▸ hu₀v₀)
      -- Pick w ∈ {w₁, w₂} distinct from v₀
      obtain ⟨w, hfw, hwy, hwv0⟩ : ∃ w, G.Adj f w ∧ w ≠ y ∧ w ≠ v₀ := by
        by_cases h : w₁ = v₀
        · exact ⟨w₂, hfw₂, hw₂y, fun h' => hw12 (h.trans h'.symm)⟩
        · exact ⟨w₁, hfw₁, hw₁y, h⟩
      refine ⟨z₁, w, hez₁, hz₁x, hfw, hwy,
        fun h => hz₁x (huniq z₁ w hez₁ hfw h).1,
        fun h => hwv0 (huniq x w hex hfw h).2,
        fun h => hz₁x (huniq z₁ y hez₁ hfy h.symm).1,
        fun u v heu hfv huv => Or.inl (huniq u v heu hfv huv).1⟩
    · by_cases hv0y : v₀ = y
      · subst v₀
        obtain ⟨z, hez, hzx, hzu0⟩ : ∃ z, G.Adj e z ∧ z ≠ x ∧ z ≠ u₀ := by
          by_cases h : z₁ = u₀
          · exact ⟨z₂, hez₂, hz₂x, fun h' => hz12 (h.trans h'.symm)⟩
          · exact ⟨z₁, hez₁, hz₁x, h⟩
        refine ⟨z, w₁, hez, hzx, hfw₁, hw₁y,
          fun h => hzu0 (huniq z w₁ hez hfw₁ h).1,
          fun h => hu0x (huniq x w₁ hex hfw₁ h).1.symm,
          fun h => hzu0 (huniq z y hez hfy h.symm).1,
          fun u v heu hfv huv => Or.inr (Or.inr (Or.inl (huniq u v heu hfv huv).2))⟩
      · -- Case 4: u₀ ≠ x, v₀ ≠ y; pick z := u₀ and w ∈ {w₁, w₂} \ {v₀}
        obtain ⟨w, hfw, hwy, hwv0⟩ : ∃ w, G.Adj f w ∧ w ≠ y ∧ w ≠ v₀ := by
          by_cases h : w₁ = v₀
          · exact ⟨w₂, hfw₂, hw₂y, fun h' => hw12 (h.trans h'.symm)⟩
          · exact ⟨w₁, hfw₁, hw₁y, h⟩
        refine ⟨u₀, w, heu₀, hu0x, hfw, hwy,
          fun h => hwv0 (huniq u₀ w heu₀ hfw h).2,
          fun h => hu0x (huniq x w hex hfw h).1.symm,
          fun h => hv0y (huniq u₀ y heu₀ hfy h.symm).2.symm,
          fun u v heu hfv huv => Or.inr (Or.inl (huniq u v heu hfv huv).1)⟩
  · push Not at hex_edge
    refine ⟨z₁, w₁, hez₁, hz₁x, hfw₁, hw₁y,
      hex_edge z₁ w₁ hez₁ hfw₁,
      hex_edge x w₁ hex hfw₁,
      fun h => hex_edge z₁ y hez₁ hfy h.symm,
      fun u v heu hfv huv => (hex_edge u v heu hfv huv).elim⟩

/-- **Proposition 4.2 (Existence of a degree-3 center):**
    Every nonempty efficient dominating set `D` of a well-ve-covered graph with `δ(G) ≥ 3`
    and `g(G) ≥ 7` contains a vertex of degree `3`. -/
theorem exists_deg_three_center_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (hDne : D.Nonempty) :
    ∃ h ∈ D, G.degree h = 3 := by
  obtain ⟨d, hdD⟩ := hDne
  have hCd_card : 1 < (G.neighborFinset d).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg d; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hCd_card
  have hda := (SimpleGraph.mem_neighborFinset G _ _).mp ha
  have hdb := (SimpleGraph.mem_neighborFinset G _ _).mp hb
  obtain ⟨e, heD, hed, x, hex, hax⟩ := exists_outside_block hg hdeg heff hdD hda
  obtain ⟨f, hfD, hfd, y, hfy, hby⟩ := exists_outside_block hg hdeg heff hdD hdb
  have ⟨hef, _⟩ := outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hed.symm hfd.symm hda hdb hab hex hax hfy hby
  obtain ⟨z, w, hez, hzx, hfw, hwy, hzw, hxw, hyz, hcov⟩ :=
    exists_valid_pair_g7 hg hdeg heff hdD heD hfD hed.symm hfd.symm hef hda hdb hab hex hax hfy hby
  obtain ⟨h, hhD, _, _, _, hdegh, _⟩ :=
    three_center_exchange_g7 hg hdeg hwvc heff hdD heD hfD hed.symm hfd.symm hef
      hda hdb hab hex hax hfy hby hez hzx hfw hwy hzw hxw hyz hcov
  exact ⟨h, hhD, hdegh⟩

/-- **Proposition 4.2 (Corollary — no `δ(G) ≥ 4`):**
    No finite nonempty well-ve-covered graph with `δ(G) ≥ 4` and `g(G) ≥ 7` admits an
    efficient dominating set. -/
theorem no_delta_ge_4_girth_7_efficient_dom [DecidableRel G.Adj]
    [Nonempty V]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 4 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) : False := by
  have hDne : D.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨d, hdD, _, _⟩ := efficientDom_exists_center heff v₀
    exact ⟨d, hdD⟩
  obtain ⟨h, _, hdegh⟩ :=
    exists_deg_three_center_g7 hg (fun v => by have := hdeg v; omega) hwvc heff hDne
  have := hdeg h
  omega

end ThreeCenterExchange

/-! ### Section 2: Kill-Set Lemma, No-Gap, and Quotient Completeness (Proposition 4.6(ii)) -/

section QuotientComplete

variable {G : SimpleGraph V}

/-- **Kill-Set Lemma at Girth ≥ 7:**
    Given distinct `d, e, f ∈ D`, `a ∈ C_d`, `x ∈ C_e` (`a ~ x`), if every `z ∈ C_e \ {x}` has a
    degree-3 center `h_z ∈ D \ {d, e, f}` with `C_{h_z} = {t_z, u_z, v_z}` distinct, `a ~ t_z`,
    `z ~ u_z`, and some `w_z ∈ C_f` with `w_z ~ v_z`, then `G` is NOT well-ve-covered!
    (Constructs an explicit independent ve-dominating set `S_kill` of size `|D| - 1`.) -/
lemma kill_set_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a x : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x)
    (hall : ∀ z, G.Adj e z → z ≠ x →
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v w, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ G.Adj a t ∧ G.Adj z u ∧ G.Adj f w ∧ G.Adj w v) :
    False := by
  classical
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  let Zset : Finset V := (G.neighborFinset e).erase x
  have hex_tup : ∀ z : V, ∃ q : (V × V × V) × (V × V), z ∈ Zset →
      q.1.1 ∈ D ∧ q.1.1 ≠ d ∧ q.1.1 ≠ e ∧ q.1.1 ≠ f ∧ G.degree q.1.1 = 3 ∧
      G.Adj q.1.1 q.1.2.1 ∧ G.Adj q.1.1 q.1.2.2 ∧ G.Adj q.1.1 q.2.1 ∧
      q.1.2.1 ≠ q.1.2.2 ∧ q.1.2.1 ≠ q.2.1 ∧ q.1.2.2 ≠ q.2.1 ∧
      G.Adj a q.1.2.1 ∧ G.Adj z q.1.2.2 ∧ G.Adj f q.2.2 ∧ G.Adj q.2.2 q.2.1 := by
    intro z
    by_cases hzZ : z ∈ Zset
    · have hzx := (Finset.mem_erase.mp hzZ).1
      have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, w, hht, hhu, hhv, htu, htv, huv, hat, hzu, hfw, hwv⟩ :=
        hall z hez hzx
      exact ⟨((h, t, u), (v, w)), fun _ =>
        ⟨hhD, hhd, hhe, hhf, hdegh, hht, hhu, hhv, htu, htv, huv, hat, hzu, hfw, hwv⟩⟩
    · exact ⟨((d, a, x), (e, f)), fun h => (hzZ h).elim⟩
  choose tup htup using hex_tup
  let hf : V → V := fun z => (tup z).1.1
  let tf : V → V := fun z => (tup z).1.2.1
  let uf : V → V := fun z => (tup z).1.2.2
  let vf : V → V := fun z => (tup z).2.1
  let wf : V → V := fun z => (tup z).2.2
  -- hf and uf are injective on Zset (≤ 1 edge between C_e and C_{hf z})
  have hf_inj : Set.InjOn hf Zset := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hh₁, _, hhe₁, _, _, _, hhu₁, _, _, _, _, _, hzu₁, _, _⟩ := htup z₁ hz₁
    obtain ⟨_, _, _, _, _, _, hhu₂, _, _, _, _, _, hzu₂, _, _⟩ := htup z₂ hz₂
    have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁).2
    have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂).2
    have hhu₂' : G.Adj (hf z₁) (uf z₂) := by rw [heq]; exact hhu₂
    exact (efficientDom_block_at_most_one_edge hg heff heD hh₁ hhe₁.symm
      hez₁ hez₂ hhu₁ hhu₂' hzu₁ hzu₂).1
  have uf_inj : Set.InjOn uf Zset := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    obtain ⟨hh₁, _, _, _, _, _, hhu₁, _, _, _, _, _, _, _, _⟩ := htup z₁ hz₁
    obtain ⟨hh₂, _, _, _, _, _, hhu₂, _, _, _, _, _, _, _, _⟩ := htup z₂ hz₂
    exact efficientDom_closed_disjoint heff hh₁ hh₂ (fun h => hne (hf_inj hz₁ hz₂ h))
      (Or.inr hhu₁) (Or.inr hhu₂) heq
  let U : Finset V := insert d (insert e (Zset.image hf))
  let X : Finset V := insert a (Zset.image uf)
  let Skill : Finset V := (D \ U) ∪ X
  have hUsub : U ⊆ D := by
    intro v hv; simp only [U, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨z, hzZ, rfl⟩
    · exact hdD
    · exact heD
    · exact (htup z hzZ).1
  have hdisj_UX : Disjoint (D \ U) X := by
    rw [Finset.disjoint_left]
    intro v hv hvX
    have hvD := (Finset.mem_sdiff.mp hv).1
    simp only [X, Finset.mem_insert, Finset.mem_image] at hvX
    rcases hvX with hva | ⟨z, hzZ, rfl⟩
    · rw [hva] at hvD; exact heff.1 d hdD a hvD hda
    · exact heff.1 (hf z) (htup z hzZ).1 (uf z) hvD (htup z hzZ).2.2.2.2.2.2.1
  -- X is independent (a ~ u_z -> 4-cycle through h_z; u_{z₁} ~ u_{z₂} -> 5-cycle through e)
  have hXind : IsIndep G X := by
    have hno_au : ∀ z ∈ Zset, ¬G.Adj a (uf z) := by
      intro z hzZ hadj
      obtain ⟨hh, hhd, _, _, _, hht, hhu, _, htu, _, _, hat, _, _, _⟩ := htup z hzZ
      exact htu (efficientDom_block_at_most_one_edge hg heff hdD hh hhd.symm
        hda hda hht hhu hat hadj).2
    have hno_uu : ∀ z₁ ∈ Zset, ∀ z₂ ∈ Zset, z₁ ≠ z₂ → ¬G.Adj (uf z₁) (uf z₂) := by
      intro z₁ hz₁ z₂ hz₂ hne hadj
      obtain ⟨hh₁, _, hhe₁, _, _, _, hhu₁, _, _, _, _, _, hzu₁, _, _⟩ := htup z₁ hz₁
      obtain ⟨hh₂, _, hhe₂, _, _, _, hhu₂, _, _, _, _, _, hzu₂, _, _⟩ := htup z₂ hz₂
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
    · exact hno_au z₂ hz₂ hadj
    · exact hno_au z₁ hz₁ hadj.symm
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
      · exact efficientDom_closed_disjoint heff h1D hdD h1U.1 (Or.inr hadj) (Or.inr hda) rfl
      · exact efficientDom_closed_disjoint heff h1D (htup z hzZ).1
          (fun h => h1U.2.2 ⟨z, hzZ, h.symm⟩) (Or.inr hadj) (Or.inr (htup z hzZ).2.2.2.2.2.2.1) rfl
    · have h2D := (Finset.mem_sdiff.mp h2).1
      have h2U := (Finset.mem_sdiff.mp h2).2
      simp only [U, Finset.mem_insert, Finset.mem_image, not_or] at h2U
      simp only [X, Finset.mem_insert, Finset.mem_image] at h1
      rcases h1 with rfl | ⟨z, hzZ, rfl⟩
      · exact efficientDom_closed_disjoint heff h2D hdD h2U.1 (Or.inr hadj.symm) (Or.inr hda) rfl
      · exact efficientDom_closed_disjoint heff h2D (htup z hzZ).1
          (fun h => h2U.2.2 ⟨z, hzZ, h.symm⟩) (Or.inr hadj.symm) (Or.inr (htup z hzZ).2.2.2.2.2.2.1) rfl
    · exact hXind v₁ h1 v₂ h2 hadj
  -- Undominated vertices of Skill lie in (C_d \ {a}) ∪ {e} ∪ {vf z : z ∈ Zset}, which is independent!
  have hSkill_ve : IsVEDominating G Skill := by
    rw [isVEDominating_iff_indep_undom]
    intro v₁ v₂ hv₁ hv₂ hadj
    have hloc : ∀ q, ¬IsDominatedBy G Skill q →
        (G.Adj d q ∧ q ≠ a) ∨ q = e ∨ ∃ z ∈ Zset, q = vf z := by
      intro q hq
      obtain ⟨h, hhD, hq_or, _⟩ := efficientDom_exists_center heff q
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_image] at hhU
        rcases hhU with hhd' | hhe' | ⟨z, hzZ, hhz'⟩
        · rw [hhd'] at hq_or
          rcases hq_or with rfl | hadj'
          · exact (hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [X]), hda.symm⟩)).elim
          · exact Or.inl ⟨hadj', fun hqa => hq (Or.inl (Finset.mem_union_right _ (by simp [X, hqa])))⟩
        · rw [hhe'] at hq_or
          rcases hq_or with rfl | hadj'
          · exact Or.inr (Or.inl rfl)
          · by_cases hqx : q = x
            · subst hqx; exact (hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [X]), hax⟩)).elim
            · have hqZ : q ∈ Zset := Finset.mem_erase.mpr ⟨hqx, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'⟩
              exact (hq (Or.inr ⟨uf q, Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem uf hqZ)), (htup q hqZ).2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)).elim
        · rw [← hhz'] at hq_or
          obtain ⟨_, _, _, _, hdegh, hht, hhu, hhv, htu, htv, huv, hat, _, _, _⟩ := htup z hzZ
          rcases hq_or with rfl | hadj'
          · exact (hq (Or.inr ⟨uf z, Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem uf hzZ)), hhu.symm⟩)).elim
          · have hCh : G.neighborFinset (hf z) = {tf z, uf z, vf z} :=
              neighborFinset_eq_triple_of_deg_three hdegh hht hhu hhv htu htv huv
            have hm : q ∈ G.neighborFinset (hf z) := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'
            rw [hCh] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [X]), hat⟩)).elim
            · exact (hq (Or.inl (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem uf hzZ))))).elim
            · exact Or.inr (Or.inr ⟨z, hzZ, rfl⟩)
      · exfalso
        have hhS : h ∈ Skill := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hq_or with rfl | hadj'
        · exact hq (Or.inl hhS)
        · exact hq (Or.inr ⟨h, hhS, hadj'⟩)
    -- Every pair in (C_d \ {a}) ∪ {e} ∪ {vf z} is non-adjacent
    have hno_ce : ∀ c, G.Adj d c → ¬G.Adj c e := fun c hdc h =>
      efficientDom_closed_disjoint heff hdD heD hde (Or.inr hdc) (Or.inr h.symm) rfl
    have hno_ev : ∀ z ∈ Zset, ¬G.Adj e (vf z) := fun z hzZ h =>
      efficientDom_closed_disjoint heff heD (htup z hzZ).1 (htup z hzZ).2.2.1.symm
        (Or.inr h) (Or.inr (htup z hzZ).2.2.2.2.2.2.2.1) rfl
    have hno_cv : ∀ c, G.Adj d c → c ≠ a → ∀ z ∈ Zset, ¬G.Adj c (vf z) := by
      intro c hdc hca z hzZ h
      obtain ⟨hh, hhd, _, _, _, hht, _, hhv, _, htv, _, hat, _, _, _⟩ := htup z hzZ
      exact hca (efficientDom_block_at_most_one_edge hg heff hdD hh hhd.symm hdc hda hhv hht h hat).1
    have hno_vv : ∀ z₁ ∈ Zset, ∀ z₂ ∈ Zset, z₁ ≠ z₂ → ¬G.Adj (vf z₁) (vf z₂) := by
      intro z₁ hz₁ z₂ hz₂ _ h
      obtain ⟨hh₁, _, _, hhf₁, _, _, _, hhv₁, _, _, _, _, _, hfw₁, hwv₁⟩ := htup z₁ hz₁
      obtain ⟨hh₂, _, _, hhf₂, _, _, _, hhv₂, _, _, _, _, _, hfw₂, hwv₂⟩ := htup z₂ hz₂
      by_cases hw : wf z₁ = wf z₂
      · have hwv₂' : G.Adj (wf z₁) (vf z₂) := by rw [hw]; exact hwv₂
        exact no_cycle3 (hg.trans' (by decide)) hwv₁.symm hwv₂' h.symm
      · exact no_cycle5 (hg.trans' (by decide)) hwv₁.symm hfw₁.symm hfw₂ hwv₂ h.symm
          (efficientDom_closed_disjoint heff hh₁ hfD hhf₁ (Or.inr hhv₁) (Or.inl rfl))
          (efficientDom_closed_disjoint heff hh₁ hfD hhf₁ (Or.inr hhv₁) (Or.inr hfw₂))
          hw
          (efficientDom_closed_disjoint heff hfD hh₂ hhf₂.symm (Or.inr hfw₁) (Or.inr hhv₂))
          (efficientDom_closed_disjoint heff hfD hh₂ hhf₂.symm (Or.inl rfl) (Or.inr hhv₂))
    rcases hloc v₁ hv₁ with ⟨hd₁, h1a⟩ | rfl | ⟨z₁, hz₁, rfl⟩ <;>
      rcases hloc v₂ hv₂ with ⟨hd₂, h2a⟩ | rfl | ⟨z₂, hz₂, rfl⟩
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hd₁ hd₂ hadj
    · exact hno_ce v₁ hd₁ hadj
    · exact hno_cv v₁ hd₁ h1a z₂ hz₂ hadj
    · exact hno_ce v₂ hd₂ hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hno_ev z₂ hz₂ hadj
    · exact hno_cv v₂ hd₂ h2a z₁ hz₁ hadj.symm
    · exact hno_ev z₁ hz₁ hadj.symm
    · by_cases h12 : z₁ = z₂
      · subst h12; exact G.ne_of_adj hadj rfl
      · exact hno_vv z₁ hz₁ z₂ hz₂ h12 hadj
  -- Compute |Skill| = |D| - 1 < |D|, contradicting well-ve-coveredness!
  have hd_not_im : d ∉ Zset.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩; exact (htup z hzZ).2.1 heq
  have he_not_im : e ∉ Zset.image hf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩; exact (htup z hzZ).2.2.1 heq
  have ha_not_im : a ∉ Zset.image uf := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨z, hzZ, heq⟩
    exact efficientDom_closed_disjoint heff hdD (htup z hzZ).1 (htup z hzZ).2.1.symm
      (Or.inr hda) (Or.inr (htup z hzZ).2.2.2.2.2.2.1) heq.symm
  have hUcard : U.card = Zset.card + 2 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [hde, hd_not_im]),
      Finset.card_insert_of_notMem he_not_im, Finset.card_image_of_injOn hf_inj]
  have hXcard : X.card = Zset.card + 1 := by
    simp only [X]
    rw [Finset.card_insert_of_notMem ha_not_im, Finset.card_image_of_injOn uf_inj]
  have hSkill_card : Skill.card = D.card - 1 := by
    rw [Finset.card_union_of_disjoint hdisj_UX, Finset.card_sdiff_of_subset hUsub, hUcard, hXcard]
    have hle : Zset.card + 2 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  have hle := card_le_of_isIndepVEDom hwvc hDmin ⟨hSkill_ind, hSkill_ve⟩
  have hDpos : 2 ≤ D.card := by
    have : Zset.card + 2 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  omega

/-- **No-Gap Lemma at Girth ≥ 7:**
    If distinct `a, b ∈ C_d` have neighbors `x ∈ C_e` and `y ∈ C_f`, then there MUST exist an edge
    between `C_e` and `C_f`. -/
lemma no_gap_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a b x y : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x) (hfy : G.Adj f y) (hby : G.Adj b y) :
    ∃ u v, G.Adj e u ∧ G.Adj f v ∧ G.Adj u v := by
  by_contra hno
  push Not at hno
  -- Every (z, w) ∈ (C_e \ {x}) × (C_f \ {y}) is valid!
  have hgrid : ∀ z w, G.Adj e z → z ≠ x → G.Adj f w → w ≠ y →
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ (G.Adj a t ∨ G.Adj b t) ∧ G.Adj z u ∧ G.Adj w v := by
    intro z w hez hzx hfw hwy
    exact three_center_exchange_g7 hg hdeg hwvc heff hdD heD hfD hde hdf hef
      hda hdb hab hex hax hfy hby hez hzx hfw hwy
      (hno z w hez hfw) (hno x w hex hfw) (fun h => hno z y hez hfy h.symm)
      (fun u v heu hfv huv => (hno u v heu hfv huv).elim)
  by_cases hred : ∀ z, G.Adj e z → z ≠ x → ∃ w, G.Adj f w ∧ w ≠ y ∧
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ G.Adj a t ∧ G.Adj z u ∧ G.Adj w v
  · exact kill_set_g7 hg hdeg hwvc heff hdD heD hfD hde hda hex hax (fun z hez hzx => by
      obtain ⟨w, hfw, _, h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hat, hzu, hwv⟩ :=
        hred z hez hzx
      exact ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, w, hht, hhu, hhv, htu, htv, huv, hat, hzu, hfw, hwv⟩)
  · push Not at hred
    obtain ⟨z₀, hez₀, hz₀x, hblue⟩ := hred
    exact kill_set_g7 hg hdeg hwvc heff hdD hfD heD hdf hdb hfy hby (fun w hfw hwy => by
      obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hab_t, hz₀u, hwv⟩ :=
        hgrid z₀ w hez₀ hz₀x hfw hwy
      have hbt : G.Adj b t := hab_t.resolve_left fun hat =>
        hblue w hfw hwy h hhD hhd hhe hhf hdegh t u v hht hhu hhv htu htv huv hat hz₀u hwv
      exact ⟨h, hhD, hhd, hhf, hhe, hdegh, t, v, u, z₀, hht, hhv, hhu, htv, htu, huv.symm, hbt, hwv, hez₀, hz₀u⟩)

/-- **Master Density / No-Case-3-4 Lemma at Girth ≥ 7:**
    For any `d, e ∈ D` (`d ≠ e`), `a ∈ C_d`, `x ∈ C_e` (`a ~ x`), there MUST exist a degree-3
    center `h ∈ D \ {d, e}` connected to BOTH `a` and some `z ∈ C_e \ {x}`!
    (This single lemma immediately yields BOTH Quotient Completeness 2(b) AND `D_3`-density 2(c)!) -/
lemma exists_deg3_Ea_from_Ce_minus_x [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e a x : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x) :
    ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ G.degree h = 3 ∧
      (∃ t, G.Adj h t ∧ G.Adj a t) ∧
      (∃ z u, G.Adj e z ∧ z ≠ x ∧ G.Adj h u ∧ G.Adj z u) := by
  by_contra hno
  push Not at hno
  -- Pick b ∈ C_d \ {a}
  have hCd_card : 1 ≤ ((G.neighborFinset d).erase a).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hda),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg d; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset d).erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hdb : G.Adj d b := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb).2
  -- Helper: for ANY f ∈ E_b (b ~ y ∈ C_f), every valid pair (z, w) gives h ∈ E_b \ {f}
  have hblue_valid : ∀ {f y z w}, f ∈ D → f ≠ d → G.Adj f y → G.Adj b y →
      G.Adj e z → z ≠ x → G.Adj f w → w ≠ y →
      ¬G.Adj z w → ¬G.Adj x w → ¬G.Adj y z →
      (∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w) →
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ G.Adj b t ∧ G.Adj z u ∧ G.Adj w v := by
    intro f y z w hfD hfd hfy hby hez hzx hfw hwy hzw hxw hyz hcov
    have ⟨hef, _⟩ := outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hfd.symm hda hdb hba.symm hex hax hfy hby
    obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hab_t, hzu, hwv⟩ :=
      three_center_exchange_g7 hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef
        hda hdb hba.symm hex hax hfy hby hez hzx hfw hwy hzw hxw hyz hcov
    have hbt : G.Adj b t := hab_t.resolve_left fun hat =>
      hno h hhD hhd hhe hdegh ⟨t, hht, hat⟩ z u hez hzx hhu hzu
    exact ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hzu, hwv⟩
  -- Key Step: for EVERY f ∈ E_b (b ~ y ∈ C_f), the unique C_e--C_f edge MUST hit x!
  have hcase2 : ∀ {f y}, f ∈ D → f ≠ d → G.Adj f y → G.Adj b y →
      ∃ w₀, G.Adj f w₀ ∧ w₀ ≠ y ∧ G.Adj x w₀ := by
    intro f y hfD hfd hfy hby
    have ⟨hef, hxy_not⟩ :=
      outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hfd.symm hda hdb hba.symm hex hax hfy hby
    obtain ⟨u₀, v₀, heu₀, hfv₀, hu₀v₀⟩ :=
      no_gap_g7 hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef hda hdb hba.symm hex hax hfy hby
    have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₀ ∧ v = v₀ :=
      fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hfD hef heu heu₀ hfv hfv₀ huv hu₀v₀
    by_cases hu0x : u₀ = x
    · subst hu0x
      exact ⟨v₀, hfv₀, fun h => hxy_not (h ▸ hu₀v₀), hu₀v₀⟩
    · exfalso
      -- Pick z₁ ∈ C_e \ {x, u₀} (exists since deg(e) ≥ 3)
      have hCe_rem : 1 ≤ (((G.neighborFinset e).erase x).erase u₀).card := by
        have hx_mem : x ∈ G.neighborFinset e := (SimpleGraph.mem_neighborFinset G _ _).mpr hex
        have hu0_mem : u₀ ∈ (G.neighborFinset e).erase x :=
          Finset.mem_erase.mpr ⟨hu0x, (SimpleGraph.mem_neighborFinset G _ _).mpr heu₀⟩
        rw [Finset.card_erase_of_mem hu0_mem, Finset.card_erase_of_mem hx_mem,
          SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg e; omega
      obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset e).erase x).erase u₀).card)
      have hz₁u0 : z₁ ≠ u₀ := (Finset.mem_erase.mp hz₁).1
      have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₁).2).1
      have hez₁ : G.Adj e z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz₁).2).2
      -- Apply kill_set_g7 on (d, f, e, b, y) for EVERY w ∈ C_f \ {y}!
      refine kill_set_g7 hg hdeg hwvc heff hdD hfD heD hfd.symm hdb hfy hby (fun w hfw hwy => ?_)
      by_cases hwv0 : w = v₀
      · -- Use z₁ (handles Case 4 w = v₀; Case 3 has v₀ = y so hwv0 is impossible)
        subst w
        obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hz₁u, hwv⟩ :=
          hblue_valid hfD hfd hfy hby hez₁ hz₁x hfw hwy
            (fun h => hz₁u0 (huniq z₁ v₀ hez₁ hfw h).1)
            (fun h => hu0x (huniq x v₀ hex hfw h).1.symm)
            (fun h => hz₁u0 (huniq z₁ y hez₁ hfy h.symm).1)
            (fun u v heu hfv huv => Or.inr (Or.inr (Or.inr (huniq u v heu hfv huv).2)))
        exact ⟨h, hhD, hhd, hhf, hhe, hdegh, t, v, u, z₁, hht, hhv, hhu, htv, htu, huv.symm, hbt, hwv, hez₁, hz₁u⟩
      · -- Use z₁ if v₀ = y (Case 3), or u₀ if v₀ ≠ y (Case 4 w ≠ v₀)!
        by_cases hv0y : v₀ = y
        · obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hz₁u, hwv⟩ :=
            hblue_valid hfD hfd hfy hby hez₁ hz₁x hfw hwy
              (fun h => hz₁u0 (huniq z₁ w hez₁ hfw h).1)
              (fun h => hu0x (huniq x w hex hfw h).1.symm)
              (fun h => hz₁u0 (huniq z₁ y hez₁ hfy h.symm).1)
              (fun u v heu hfv huv => Or.inr (Or.inr (Or.inl (hv0y ▸ (huniq u v heu hfv huv).2))))
          exact ⟨h, hhD, hhd, hhf, hhe, hdegh, t, v, u, z₁, hht, hhv, hhu, htv, htu, huv.symm, hbt, hwv, hez₁, hz₁u⟩
        · obtain ⟨h, hhD, hhd, hhe, hhf, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hu₀u, hwv⟩ :=
            hblue_valid hfD hfd hfy hby heu₀ hu0x hfw hwy
              (fun h => hwv0 (huniq u₀ w heu₀ hfw h).2)
              (fun h => hu0x (huniq x w hex hfw h).1.symm)
              (fun h => hv0y (huniq u₀ y heu₀ hfy h.symm).2.symm)
              (fun u v heu hfv huv => Or.inr (Or.inl (huniq u v heu hfv huv).1))
          exact ⟨h, hhD, hhd, hhf, hhe, hdegh, t, v, u, u₀, hht, hhv, hhu, htv, htu, huv.symm, hbt, hwv, heu₀, hu₀u⟩
  -- Now pick ONE f ∈ E_b (b ~ y ∈ C_f), get Case 2 edge x ~ w₀, pick z ∈ C_e \ {x} and w ∈ C_f \ {y, w₀}:
  obtain ⟨f, hfD, hfd, y, hfy, hby⟩ := exists_outside_block hg hdeg heff hdD hdb
  have ⟨hef, _⟩ :=
    outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hfd.symm hda hdb hba.symm hex hax hfy hby
  obtain ⟨w₀, hfw₀, hw₀y, hxw₀⟩ := hcase2 hfD hfd hfy hby
  -- Pick z ∈ C_e \ {x} and w ∈ C_f \ {y, w₀}
  have hCe_pos : 0 < ((G.neighborFinset e).erase x).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg e; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hCe_pos
  have hzx := (Finset.mem_erase.mp hz).1
  have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz).2
  have hCf_pos : 0 < (((G.neighborFinset f).erase y).erase w₀).card := by
    have hy_mem : y ∈ G.neighborFinset f := (SimpleGraph.mem_neighborFinset G _ _).mpr hfy
    have hw0_mem : w₀ ∈ (G.neighborFinset f).erase y :=
      Finset.mem_erase.mpr ⟨hw₀y, (SimpleGraph.mem_neighborFinset G _ _).mpr hfw₀⟩
    rw [Finset.card_erase_of_mem hw0_mem, Finset.card_erase_of_mem hy_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg f; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hCf_pos
  have hww0 := (Finset.mem_erase.mp hw).1
  have hwy := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hfw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  have huniq_ef : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∧ v = w₀ :=
    fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hfD hef heu hex hfv hfw₀ huv hxw₀
  obtain ⟨h, hhD, hhd, hhe, _, _, t, u, _, hht, hhu, _, _, _, _, hbt, hzu, _⟩ :=
    hblue_valid hfD hfd hfy hby hez hzx hfw hwy
      (fun h' => hzx (huniq_ef z w hez hfw h').1)
      (fun h' => hww0 (huniq_ef x w hex hfw h').2)
      (fun h' => hzx (huniq_ef z y hez hfy h'.symm).1)
      (fun u v heu hfv huv => Or.inl (huniq_ef u v heu hfv huv).1)
  -- Now h ∈ E_b, so hcase2 gives an edge x ~ w₀' between C_e and C_h, contradicting z ~ u (z ≠ x)!
  obtain ⟨w₀', hhw₀', _, hxw₀'⟩ := hcase2 hhD hhd hht hbt
  exact hzx (efficientDom_block_at_most_one_edge hg heff heD hhD hhe.symm hez hex hhu hhw₀' hzu hxw₀').1

/-- **Proposition 4.6(ii) — Quotient Completeness (`G / D ≅ K_{|D|}`):**
    In every finite connected well-ve-covered graph `G` with `δ(G) ≥ 3`, `g(G) ≥ 7`, and an
    efficient dominating set `D`, there is a (unique) edge between `C_d` and `C_q` for ALL
    distinct `d, q ∈ D`. -/
theorem quotient_complete_g7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    ∀ d ∈ D, ∀ q ∈ D, d ≠ q → ∃ u v, G.Adj d u ∧ G.Adj q v ∧ G.Adj u v := by
  let QAdj (d₁ d₂ : V) : Prop := d₁ ≠ d₂ ∧ ∃ u v, G.Adj d₁ u ∧ G.Adj d₂ v ∧ G.Adj u v
  -- First show: there cannot exist distinct d, e, q ∈ D with QAdj d e, QAdj e q, ¬QAdj d q!
  have hno_two_hop : ∀ d ∈ D, ∀ e ∈ D, ∀ q ∈ D, d ≠ q → QAdj d e → QAdj e q → ¬QAdj d q → False := by
    intro d hdD e heD q hqD hdq ⟨hde, a, x, hda, hex, hax⟩ ⟨heq, w_e, u_q, hewe, hquq, hweuq⟩ hno_dq
    -- Step 1: w_e must equal x (else no_gap_g7 at center e gives QAdj d q!)
    have hwe_eq : w_e = x := by
      by_contra hne
      obtain ⟨u, v, hdu, hqv, huv⟩ :=
        no_gap_g7 hg hdeg hwvc heff heD hdD hqD hde.symm heq hdq hex hewe (Ne.symm hne) hda hax.symm hquq hweuq
      exact hno_dq ⟨hdq, u, v, hdu, hqv, huv⟩
    subst w_e
    -- Step 2: By exists_deg3_Ea_from_Ce_minus_x, there is p ∈ E_a \ {e} with z ∈ C_e \ {x} adjacent to s ∈ C_p!
    obtain ⟨p, hpD, hpd, hpe, _, ⟨t, hpt, hat⟩, ⟨z, s, hez, hzx, hps, hzs⟩⟩ :=
      exists_deg3_Ea_from_Ce_minus_x hg hdeg hwvc heff hdD heD hde hda hex hax
    -- Note p ≠ q since QAdj d p holds while ¬QAdj d q!
    have hpq : p ≠ q := by
      intro h; subst h; exact hno_dq ⟨hdq, a, t, hda, hpt, hat⟩
    -- At center e: x ≠ z connect to u_q ∈ C_q and s ∈ C_p, so no_gap_g7 gives an edge v_p ~ v_q between C_p and C_q!
    obtain ⟨v_q, v_p, hqvq, hpvp, hvqvp⟩ :=
      no_gap_g7 hg hdeg hwvc heff heD hqD hpD heq hpe.symm hpq.symm hex hez hzx.symm hquq hweuq hps hzs
    -- At center p: t connects to a ∈ C_d and v_p connects to v_q ∈ C_q; since ¬QAdj d q, no_gap_g7 forces v_p = t!
    have hvp_eq : v_p = t := by
      by_contra hne
      obtain ⟨u, v, hdu, hqv, huv⟩ :=
        no_gap_g7 hg hdeg hwvc heff hpD hdD hqD hpd hpq hdq hpt hpvp (Ne.symm hne) hda hat.symm hqvq hvqvp.symm
      exact hno_dq ⟨hdq, u, v, hdu, hqv, huv⟩
    subst v_p
    -- Now a - x - u_q and a - t - v_q give a 4-cycle (if u_q = v_q) or 6-cycle (if u_q ≠ v_q)!
    have hd_e := fun u v hu hv => efficientDom_closed_disjoint heff hdD heD hde (x := u) (y := v) hu hv
    have hd_q := fun u v hu hv => efficientDom_closed_disjoint heff hdD hqD hdq (x := u) (y := v) hu hv
    have hd_p := fun u v hu hv => efficientDom_closed_disjoint heff hdD hpD hpd.symm (x := u) (y := v) hu hv
    have he_q := fun u v hu hv => efficientDom_closed_disjoint heff heD hqD heq (x := u) (y := v) hu hv
    have he_p := fun u v hu hv => efficientDom_closed_disjoint heff heD hpD hpe.symm (x := u) (y := v) hu hv
    have hq_p := fun u v hu hv => efficientDom_closed_disjoint heff hqD hpD hpq.symm (x := u) (y := v) hu hv
    by_cases huv : u_q = v_q
    · subst huv
      exact no_cycle4 (hg.trans' (by decide)) hax hweuq hvqvp hat.symm
        (hd_q a u_q (Or.inr hda) (Or.inr hquq))
        (he_p x t (Or.inr hex) (Or.inr hpt))
    · refine no_cycle6 (hg.trans' (by decide)) hax hweuq hquq.symm hqvq hvqvp hat.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hd_e a x (Or.inr hda) (Or.inr hex), hd_q a u_q (Or.inr hda) (Or.inr hquq),
          hd_q a q (Or.inr hda) (Or.inl rfl), hd_q a v_q (Or.inr hda) (Or.inr hqvq),
          hd_p a t (Or.inr hda) (Or.inr hpt)⟩,
        ⟨he_q x u_q (Or.inr hex) (Or.inr hquq), he_q x q (Or.inr hex) (Or.inl rfl),
          he_q x v_q (Or.inr hex) (Or.inr hqvq), he_p x t (Or.inr hex) (Or.inr hpt)⟩,
        ⟨hquq.symm.ne, huv, hq_p u_q t (Or.inr hquq) (Or.inr hpt)⟩,
        ⟨hqvq.ne, hq_p q t (Or.inl rfl) (Or.inr hpt)⟩,
        hq_p v_q t (Or.inr hqvq) (Or.inr hpt)⟩
  -- Now prove QAdj d q for all distinct d, q ∈ D by induction along a walk in G from q to d!
  have hwalk_rev : ∀ {u d' : V} (p : G.Walk u d'), d' ∈ D →
      ∀ h ∈ D, (u = h ∨ G.Adj h u) → h = d' ∨ QAdj d' h := by
    intro u d' p
    induction p with
    | nil =>
      intro hd'D h hhD hd_or
      left
      by_contra hne
      exact efficientDom_closed_disjoint heff hhD hd'D hne hd_or (Or.inl rfl) rfl
    | @cons u v' d' huv' p' ih =>
      intro hd'D h hhD hu_or
      obtain ⟨h', hh'D, hv'_or, _⟩ := efficientDom_exists_center heff v'
      have ih' := ih hd'D h' hh'D hv'_or
      by_cases hheq : h = h'
      · exact hheq ▸ ih'
      · have hq_step : QAdj h' h := by
          refine ⟨Ne.symm hheq, ?_⟩
          rcases hu_or with huh | hhu
          · rcases hv'_or with hv'h' | hh'v'
            · exact (heff.1 h hhD h' hh'D (huh ▸ hv'h' ▸ huv')).elim
            · exact (efficientDom_closed_disjoint heff hhD hh'D hheq (Or.inr (huh ▸ huv')) (Or.inr hh'v') rfl).elim
          · rcases hv'_or with hv'h' | hh'v'
            · exact (efficientDom_closed_disjoint heff hhD hh'D hheq (Or.inr hhu) (Or.inr (hv'h' ▸ huv'.symm)) rfl).elim
            · exact ⟨v', u, hh'v', hhu, huv'.symm⟩
        rcases ih' with hh'd' | hd'h'
        · rw [hh'd'] at hq_step; exact Or.inr hq_step
        · by_cases hhd : h = d'
          · exact Or.inl hhd
          · right
            by_contra hno_dh
            exact hno_two_hop d' hd'D h' hh'D h hhD (Ne.symm hhd) hd'h' hq_step hno_dh
  intro d hdD q hqD hdq
  obtain ⟨w⟩ := hconn d q
  rcases hwalk_rev w.reverse hdD q hqD (Or.inl rfl) with rfl | ⟨_, hres⟩
  · exact (hdq rfl).elim
  · exact hres

/-- **Proposition 4.6(ii) (Existence and uniqueness form):**
    Under the hypotheses of `quotient_complete_g7`, between every two distinct blocks `C_d` and
    `C_q` (`d, q ∈ D`) there is a **unique** pair `(u, v) ∈ C_d × C_q` with `G.Adj u v`. -/
theorem quotient_unique_edge_g7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    ∀ d ∈ D, ∀ q ∈ D, d ≠ q → ∃! p : V × V, G.Adj d p.1 ∧ G.Adj q p.2 ∧ G.Adj p.1 p.2 := by
  intro d hdD q hqD hdq
  obtain ⟨u, v, hdu, hqv, huv⟩ := quotient_complete_g7 hconn hg hdeg hwvc heff d hdD q hqD hdq
  refine ⟨(u, v), ⟨hdu, hqv, huv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hdu', hqv', huv'⟩
  have ⟨hu, hv⟩ := efficientDom_block_at_most_one_edge hg heff hdD hqD hdq hdu' hdu hqv' hqv huv' huv
  exact Prod.ext hu hv

end QuotientComplete

/-! ### Section 3: Degree-3 Block Density and Moore–Cauchy–Schwarz Bound (Proposition 4.6(i),(iii)) -/

section DensityAndMoore

variable {G : SimpleGraph V}

/-- **Proposition 4.6(i) — `D_3`-Density:**
    Every vertex `a ∈ V \ D` (i.e. `a ∈ C_d` for `d ∈ D`) is adjacent to vertices in at least
    TWO distinct degree-3 blocks `C_{h₁}, C_{h₂}` (`h₁, h₂ ∈ D \ {d}`, `deg(h₁) = deg(h₂) = 3`). -/
theorem deg_three_density_g7 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d a : V} (hdD : d ∈ D) (hda : G.Adj d a) :
    ∃ h₁ ∈ D, ∃ h₂ ∈ D, h₁ ≠ d ∧ h₂ ≠ d ∧ h₁ ≠ h₂ ∧
      G.degree h₁ = 3 ∧ G.degree h₂ = 3 ∧
      (∃ t₁, G.Adj h₁ t₁ ∧ G.Adj a t₁) ∧ (∃ t₂, G.Adj h₂ t₂ ∧ G.Adj a t₂) := by
  obtain ⟨e, heD, hed, x, hex, hax⟩ := exists_outside_block hg hdeg heff hdD hda
  obtain ⟨h₁, hh₁D, hh₁d, _, hdeg1, ⟨t₁, hh₁t₁, hat₁⟩, _⟩ :=
    exists_deg3_Ea_from_Ce_minus_x hg hdeg hwvc heff hdD heD hed.symm hda hex hax
  obtain ⟨h₂, hh₂D, hh₂d, hh₂1, hdeg2, ⟨t₂, hh₂t₂, hat₂⟩, _⟩ :=
    exists_deg3_Ea_from_Ce_minus_x hg hdeg hwvc heff hdD hh₁D hh₁d.symm hda hh₁t₁ hat₁
  exact ⟨h₁, hh₁D, h₂, hh₂D, hh₁d, hh₂d, hh₂1.symm, hdeg1, hdeg2, ⟨t₁, hh₁t₁, hat₁⟩, ⟨t₂, hh₂t₂, hat₂⟩⟩

/-- Exact block-degree identities and Moore radius-2 sum bound at girth `≥ 7`:
    in a connected well-ve-covered graph `G` (`δ ≥ 3`, `g ≥ 7`) with efficient dominating set `D`,
    letting `W = V \ D`, the blocks `{C_d : d ∈ D}` partition `W`, every block satisfies
    `∑_{u ∈ C_d} (deg(u) - 1) = |D| - 1`, `|W| = ∑_{d ∈ D} deg(d)`, and
    `|W| + ∑_{x ∈ W} (deg(x) - 1)^2 ≤ |D| * |W|`. -/
lemma moore_block_identities_g7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    (D.biUnion (fun d => G.neighborFinset d) = Finset.univ \ D) ∧
    (Set.PairwiseDisjoint (↑D : Set V) (fun d => G.neighborFinset d)) ∧
    ((Finset.univ \ D).card = ∑ d ∈ D, G.degree d) ∧
    (∀ d ∈ D, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) = D.card - 1) ∧
    ((Finset.univ \ D).card + ∑ x ∈ Finset.univ \ D, (G.degree x - 1) ^ 2 ≤
      D.card * (Finset.univ \ D).card) := by
  classical
  let W : Finset V := Finset.univ \ D
  -- Neighbors of u inside W (for u ∈ W, this is N(u) \ {center(u)})
  let N1 (u : V) : Finset V := (G.neighborFinset u).filter (fun x => x ∉ D)
  let N2 (u : V) : Finset V := (N1 u).biUnion (fun x => (N1 x).erase u)
  let B (u : V) : Finset V := insert u (N1 u ∪ N2 u)
  have hN1_card : ∀ u ∈ W, (N1 u).card = G.degree u - 1 := by
    intro u hu
    have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
    obtain ⟨d, hdD, hdu_or, huniq⟩ := efficientDom_exists_center heff u
    have hdu : G.Adj d u := hdu_or.resolve_left (fun h => huD (h ▸ hdD))
    have hN1_eq : N1 u = (G.neighborFinset u).erase d := by
      ext x
      simp only [N1, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hux, hxD⟩
        exact ⟨fun h => hxD (h ▸ hdD), hux⟩
      · rintro ⟨hxd, hux⟩
        refine ⟨hux, fun hxD => hxd (huniq x hxD (Or.inr hux.symm))⟩
    rw [hN1_eq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hdu.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hBsub : ∀ u ∈ W, B u ⊆ W := by
    intro u hu w hw
    simp only [B, Finset.mem_insert, Finset.mem_union, N1, N2, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_filter] at hw
    rcases hw with rfl | ⟨_, hwD⟩ | ⟨_, _, _, _, hwD⟩
    · exact hu
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwD⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwD⟩
  -- For any u ∈ W: |B u| = 1 + ∑_{x ∈ N1 u} (N1 x).card
  have hBcard : ∀ u ∈ W, (B u).card = 1 + ∑ x ∈ N1 u, (N1 x).card := by
    intro u hu
    have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
    have hu_n1 : u ∉ N1 u := by
      simp only [N1, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact fun h => G.ne_of_adj h.1 rfl
    have hu_n2 : u ∉ N2 u := by
      simp only [N2, Finset.mem_biUnion, Finset.mem_erase]
      rintro ⟨_, _, hne, _⟩; exact hne rfl
    have hdisj_12 : Disjoint (N1 u) (N2 u) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have huw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw1).1
      rcases Finset.mem_biUnion.mp hw2 with ⟨x, hx1, hwx⟩
      have hux := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx1).1
      have hxw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwx).2).1
      exact no_cycle3 (hg.trans' (by decide)) hux hxw huw.symm
    have hpw_n2 : Set.PairwiseDisjoint (↑(N1 u) : Set V) (fun x => (N1 x).erase u) := by
      intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hux₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₁).1
      have hux₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₂).1
      have hwu := (Finset.mem_erase.mp hw1).1
      have hx₁w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw1).2).1
      have hx₂w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw2).2).1
      exact no_cycle4 (hg.trans' (by decide)) hux₁ hx₁w hx₂w.symm hux₂.symm hwu.symm hne
    have hN2_card : (N2 u).card = ∑ x ∈ N1 u, ((N1 x).card - 1) := by
      rw [Finset.card_biUnion hpw_n2]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hux := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx).1
      have hu_in : u ∈ N1 x := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux.symm, huD⟩
      exact Finset.card_erase_of_mem hu_in
    have hsum_add : (N1 u).card + ∑ x ∈ N1 u, ((N1 x).card - 1) = ∑ x ∈ N1 u, (N1 x).card := by
      have hpos : ∀ x ∈ N1 u, 1 ≤ (N1 x).card := by
        intro x hx
        have hux := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx).1
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux.symm, huD⟩⟩
      have h1 : (N1 u).card = ∑ _x ∈ N1 u, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := hpos x hx; omega
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp [hu_n1, hu_n2]),
      Finset.card_union_of_disjoint hdisj_12, hN2_card]
    omega
  -- For each d ∈ D, the balls B(u) for u ∈ C_d are pairwise disjoint subsets of W (no cycle ≤ 6!)
  have hblock_bound : ∀ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card) ≤ W.card := by
    intro d hdD
    have hCdW : G.neighborFinset d ⊆ W := by
      intro u hu
      have hdu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huD => heff.1 d hdD u huD hdu⟩
    have hpw : Set.PairwiseDisjoint (↑(G.neighborFinset d) : Set V) B := by
      intro u₁ hu₁ u₂ hu₂ h12
      have hdu₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
      have hdu₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₂
      have hu₁₂_not : ¬G.Adj u₁ u₂ := efficientDom_block_indep (hg.trans' (by decide)) heff hdu₁ hdu₂
      have hno_n1 : ∀ a b, G.Adj d a → G.Adj d b → a ≠ b → b ∉ N1 a := fun a b hda hdb _ hb =>
        efficientDom_block_indep (hg.trans' (by decide)) heff hda hdb
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hb).1)
      have hno_n2 : ∀ a b, G.Adj d a → G.Adj d b → a ≠ b → b ∉ N2 a := by
        intro a b hda hdb hab hb
        rcases Finset.mem_biUnion.mp hb with ⟨x, hx1, hbx⟩
        have hax := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx1).1
        have hxD : x ∉ D := (Finset.mem_filter.mp hx1).2
        have hxb := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hbx).2).1
        exact no_cycle4 (hg.trans' (by decide)) hda hax hxb hdb.symm (fun h => hxD (h ▸ hdD)) hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [B, Finset.mem_insert, Finset.mem_union] at hw1 hw2
      rcases hw1 with hwu1 | hw1 | hw1 <;> rcases hw2 with hwu2 | hw2 | hw2
      · exact h12 (hwu1.symm.trans hwu2)
      · exact hno_n1 u₂ u₁ hdu₂ hdu₁ h12.symm (hwu1 ▸ hw2)
      · exact hno_n2 u₂ u₁ hdu₂ hdu₁ h12.symm (hwu1 ▸ hw2)
      · exact hno_n1 u₁ u₂ hdu₁ hdu₂ h12 (hwu2 ▸ hw1)
      · have hu₁w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw1).1
        have hwD := (Finset.mem_filter.mp hw1).2
        have hu₂w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw2).1
        exact no_cycle4 (hg.trans' (by decide)) hdu₁ hu₁w hu₂w.symm hdu₂.symm (fun h => hwD (h ▸ hdD)) h12
      · have hu₁w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw1).1
        have hwD := (Finset.mem_filter.mp hw1).2
        rcases Finset.mem_biUnion.mp hw2 with ⟨x, hx1, hwx⟩
        have hu₂x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx1).1
        have hxD := (Finset.mem_filter.mp hx1).2
        have hwu₂ := (Finset.mem_erase.mp hwx).1
        have hxw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwx).2).1
        exact no_cycle5 (hg.trans' (by decide)) hdu₁ hu₁w hxw.symm hu₂x.symm hdu₂.symm
          (fun h => hwD (h ▸ hdD)) (fun h => hxD (h ▸ hdD))
          (fun h => hu₁₂_not (h ▸ hu₂x.symm)) h12 hwu₂
      · exact hno_n2 u₁ u₂ hdu₁ hdu₂ h12 (hwu2 ▸ hw1)
      · have hu₂w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw2).1
        have hwD := (Finset.mem_filter.mp hw2).2
        rcases Finset.mem_biUnion.mp hw1 with ⟨x, hx1, hwx⟩
        have hu₁x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx1).1
        have hxD := (Finset.mem_filter.mp hx1).2
        have hwu₁ := (Finset.mem_erase.mp hwx).1
        have hxw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwx).2).1
        exact no_cycle5 (hg.trans' (by decide)) hdu₂ hu₂w hxw.symm hu₁x.symm hdu₁.symm
          (fun h => hwD (h ▸ hdD)) (fun h => hxD (h ▸ hdD))
          (fun h => hu₁₂_not (h ▸ hu₁x)) h12.symm hwu₁
      · rcases Finset.mem_biUnion.mp hw1 with ⟨x₁, hx₁, hwx₁⟩
        rcases Finset.mem_biUnion.mp hw2 with ⟨x₂, hx₂, hwx₂⟩
        have hu₁x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₁).1
        have hx₁D := (Finset.mem_filter.mp hx₁).2
        have hwu₁ := (Finset.mem_erase.mp hwx₁).1
        have hx₁w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwx₁).2).1
        have hwD := (Finset.mem_filter.mp (Finset.mem_erase.mp hwx₁).2).2
        have hu₂x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₂).1
        have hx₂D := (Finset.mem_filter.mp hx₂).2
        have hwu₂ := (Finset.mem_erase.mp hwx₂).1
        have hx₂w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwx₂).2).1
        by_cases hx12 : x₁ = x₂
        · subst hx12
          exact no_cycle4 (hg.trans' (by decide)) hdu₁ hu₁x₁ hu₂x₂.symm hdu₂.symm (fun h => hx₁D (h ▸ hdD)) h12
        · refine no_cycle6 (hg.trans' (by decide)) hdu₁ hu₁x₁ hx₁w hx₂w.symm hu₂x₂.symm hdu₂.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨hdu₁.ne, fun h => hx₁D (h ▸ hdD), fun h => hwD (h ▸ hdD),
              fun h => hx₂D (h ▸ hdD), hdu₂.ne⟩,
            ⟨hu₁x₁.ne, hwu₁.symm, fun h => hu₁₂_not (h ▸ hu₂x₂.symm), h12⟩,
            ⟨hx₁w.ne, hx12, fun h => hu₁₂_not (h ▸ hu₁x₁)⟩,
            ⟨hx₂w.symm.ne, hwu₂⟩, hu₂x₂.symm.ne⟩
    calc ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card)
        = ∑ u ∈ G.neighborFinset d, (B u).card :=
          Finset.sum_congr rfl fun u hu => (hBcard u (hCdW hu)).symm
      _ = ((G.neighborFinset d).biUnion B).card := (Finset.card_biUnion hpw).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun u hu => hBsub u (hCdW hu))
  -- Partition W into blocks {C_d : d ∈ D}
  have hWpart : D.biUnion (fun d => G.neighborFinset d) = W := by
    ext u
    simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, W, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hdD, hdu⟩ huD; exact heff.1 d hdD u huD hdu
    · intro huD
      obtain ⟨d, hdD, hdu_or, _⟩ := efficientDom_exists_center heff u
      exact ⟨d, hdD, hdu_or.resolve_left (fun h => huD (h ▸ hdD))⟩
  have hDpw : Set.PairwiseDisjoint (↑D : Set V) (fun d => G.neighborFinset d) := by
    intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact efficientDom_closed_disjoint heff hd₁ hd₂ hne
      (Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp hu₁))
      (Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp hu₂)) rfl
  have hW_sum_deg : W.card = ∑ d ∈ D, G.degree d := by
    rw [← hWpart, Finset.card_biUnion hDpw]
    exact Finset.sum_congr rfl fun d _ => SimpleGraph.card_neighborFinset_eq_degree G d
  -- Sum hblock_bound over d ∈ D: M + ∑_{x ∈ W} (N1 x).card^2 ≤ N * M
  have hsum_sq_N1 : W.card + ∑ x ∈ W, (N1 x).card ^ 2 ≤ D.card * W.card := by
    have h1 : ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card) ≤ D.card * W.card := by
      calc ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card)
          ≤ ∑ _d ∈ D, W.card := Finset.sum_le_sum fun d hdD => hblock_bound d hdD
        _ = D.card * W.card := by simp
    have h2 : ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card) =
        W.card + ∑ u ∈ W, ∑ x ∈ N1 u, (N1 x).card := by
      rw [← Finset.sum_biUnion hDpw, hWpart, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : ∑ u ∈ W, ∑ x ∈ N1 u, (N1 x).card = ∑ x ∈ W, (N1 x).card ^ 2 := by
      have hcomm : ∀ u ∈ W, ∑ x ∈ N1 u, (N1 x).card = ∑ x ∈ W, if x ∈ N1 u then (N1 x).card else 0 := by
        intro u _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, W, N1, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      rw [Finset.sum_congr rfl hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
      have hsym : ∀ u ∈ W, (x ∈ N1 u ↔ u ∈ N1 x) := by
        intro u hu
        have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
        simp only [N1, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h, _⟩ => ⟨h.symm, huD⟩, fun ⟨h, _⟩ => ⟨h.symm, hxD⟩⟩
      calc ∑ u ∈ W, (if x ∈ N1 u then (N1 x).card else 0)
          = ∑ u ∈ W, (if u ∈ N1 x then (N1 x).card else 0) :=
            Finset.sum_congr rfl fun u hu => by rw [if_congr (hsym u hu) rfl rfl]
        _ = ∑ _u ∈ W.filter (fun u => u ∈ N1 x), (N1 x).card := (Finset.sum_filter _ _).symm
        _ = (N1 x).card * (N1 x).card := by
            have hfilt : W.filter (fun u => u ∈ N1 x) = N1 x := by
              ext u; simp only [Finset.mem_filter, W, N1, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            rw [hfilt, Finset.sum_const, smul_eq_mul]
        _ = (N1 x).card ^ 2 := (sq _).symm
    omega
  have hsum_sq : W.card + ∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ D.card * W.card := by
    have hcongr : ∑ x ∈ W, (G.degree x - 1) ^ 2 = ∑ x ∈ W, (N1 x).card ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hN1_card x hx]
    rw [hcongr]; exact hsum_sq_N1
  have hblock_sum : ∀ d ∈ D, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) = D.card - 1 := by
    intro d hdD
    have hcongr : ∑ u ∈ G.neighborFinset d, (G.degree u - 1) = ∑ u ∈ G.neighborFinset d, (N1 u).card :=
      Finset.sum_congr rfl fun u hu => by
        have hdu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
        have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huD => heff.1 d hdD u huD hdu⟩
        exact (hN1_card u huW).symm
    rw [hcongr]
    let E_d : Finset V := (G.neighborFinset d).biUnion N1
    have hpw_N1 : Set.PairwiseDisjoint (↑(G.neighborFinset d) : Set V) N1 := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hdu₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
      have hdu₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₂
      have hu₁x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₁).1
      have hxD := (Finset.mem_filter.mp hx₁).2
      have hu₂x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hx₂).1
      exact no_cycle4 (hg.trans' (by decide)) hdu₁ hu₁x hu₂x.symm hdu₂.symm (fun h => hxD (h ▸ hdD)) hne
    have hcard_Ed : E_d.card = ∑ u ∈ G.neighborFinset d, (N1 u).card := Finset.card_biUnion hpw_N1
    have hcenter_ex : ∀ x : V, ∃ e : V, x ∈ E_d → e ∈ D.erase d ∧ G.Adj e x := by
      intro x
      by_cases hx : x ∈ E_d
      · rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
        have hdu := (SimpleGraph.mem_neighborFinset G _ _).mp hu
        have hux := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hxu).1
        have hxD := (Finset.mem_filter.mp hxu).2
        obtain ⟨e, heD, hx_or, _⟩ := efficientDom_exists_center heff x
        have hex : G.Adj e x := hx_or.resolve_left (fun h => hxD (h ▸ heD))
        have hed : e ≠ d := fun h => no_cycle3 (hg.trans' (by decide)) hdu hux (h ▸ hex).symm
        exact ⟨e, fun _ => ⟨Finset.mem_erase.mpr ⟨hed, heD⟩, hex⟩⟩
      · exact ⟨d, fun h => (hx h).elim⟩
    choose ctr hctr using hcenter_ex
    have hbij : Finset.card E_d = Finset.card (D.erase d) := by
      apply Finset.card_bij (fun x _ => ctr x)
      · intro x hx; exact (hctr x hx).1
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_biUnion.mp hx₁ with ⟨u₁, hu₁, hxu₁⟩
        rcases Finset.mem_biUnion.mp hx₂ with ⟨u₂, hu₂, hxu₂⟩
        have hdu₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
        have hdu₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₂
        have hu₁x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hxu₁).1
        have hu₂x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hxu₂).1
        have ⟨he₁mem, he₁x₁⟩ := hctr x₁ hx₁
        have ⟨_, he₂x₂⟩ := hctr x₂ hx₂
        have he₁d := (Finset.mem_erase.mp he₁mem).1
        have he₁D := (Finset.mem_erase.mp he₁mem).2
        have he₁x₂ : G.Adj (ctr x₁) x₂ := by rw [heq]; exact he₂x₂
        exact (efficientDom_block_at_most_one_edge hg heff hdD he₁D he₁d.symm
          hdu₁ hdu₂ he₁x₁ he₁x₂ hu₁x₁ hu₂x₂).2
      · intro e he
        have hed := (Finset.mem_erase.mp he).1
        have heD := (Finset.mem_erase.mp he).2
        obtain ⟨u, x, hdu, hex, hux⟩ := quotient_complete_g7 hconn hg hdeg hwvc heff d hdD e heD hed.symm
        have hxD : x ∉ D := fun h => heff.1 e heD x h hex
        have hxEd : x ∈ E_d := Finset.mem_biUnion.mpr ⟨u, (SimpleGraph.mem_neighborFinset G _ _).mpr hdu,
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux, hxD⟩⟩
        refine ⟨x, hxEd, ?_⟩
        have ⟨hc_mem, hcx⟩ := hctr x hxEd
        exact heff.2.2 x hxD (ctr x) (Finset.mem_erase.mp hc_mem).2 e heD hcx hex
    rw [← hcard_Ed, hbij, Finset.card_erase_of_mem hdD]
  exact ⟨hWpart, hDpw, hW_sum_deg, hblock_sum, hsum_sq⟩

/-- Elementary Cauchy–Schwarz inequality on a finite set of natural numbers:
    `(∑ x ∈ s, f x)^2 ≤ s.card * ∑ x ∈ s, (f x)^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have hterm : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) := fun x y => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : ∑ x ∈ s, ∑ y ∈ s, (2 * (f x : ℤ) * (f y : ℤ)) =
        2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      have : ∀ x : α, ∑ y ∈ s, (2 * (f x : ℤ) * (f y : ℤ)) =
          (2 * (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) := fun x => (Finset.mul_sum _ _ _).symm
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmul, ← Finset.mul_sum]
    ring
  have hcs_z : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast hcs_z

/-- **Proposition 4.6(iii) — Moore–Cauchy–Schwarz Inequality:**
    In every finite connected well-ve-covered graph `G` with `δ(G) ≥ 3`, `g(G) ≥ 7`, and an
    efficient dominating set `D`, letting `N = |D|` and `M = |V \ D|`, we have
    `N^2 (N - 1) ≤ M^2`. -/
theorem moore_cauchy_schwarz_g7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    D.card * D.card * (D.card - 1) ≤ (Fintype.card V - D.card) * (Fintype.card V - D.card) := by
  classical
  let W : Finset V := Finset.univ \ D
  have hWcard : W.card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  rw [← hWcard]
  obtain ⟨hWpart, hDpw, _, hblock_sum, hsum_sq⟩ := moore_block_identities_g7 hconn hg hdeg hwvc heff
  have hsum_deg : ∑ x ∈ W, (G.degree x - 1) = D.card * (D.card - 1) := by
    dsimp only [W]
    rw [← hWpart, Finset.sum_biUnion hDpw, Finset.sum_congr rfl hblock_sum, Finset.sum_const, smul_eq_mul]
  have hcs := finset_sq_sum_le_card_mul_sum_sq W (fun x => G.degree x - 1)
  rw [hsum_deg] at hcs
  by_cases hN : D.card ≤ 1
  · have : D.card - 1 = 0 := by omega
    rw [this]; simp
  · have hpos : 0 < D.card - 1 := by omega
    have hsq_le : ∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ (D.card - 1) * W.card := by
      dsimp only [W] at hsum_sq ⊢
      have : D.card * (Finset.univ \ D).card = (Finset.univ \ D).card + (D.card - 1) * (Finset.univ \ D).card := by
        calc D.card * (Finset.univ \ D).card = (1 + (D.card - 1)) * (Finset.univ \ D).card := by congr 1; omega
          _ = (Finset.univ \ D).card + (D.card - 1) * (Finset.univ \ D).card := by ring
      omega
    have hmul : (D.card * (D.card - 1)) ^ 2 ≤ (D.card - 1) * (W.card * W.card) := by
      calc (D.card * (D.card - 1)) ^ 2
          ≤ W.card * ∑ x ∈ W, (G.degree x - 1) ^ 2 := hcs
        _ ≤ W.card * ((D.card - 1) * W.card) := Nat.mul_le_mul_left _ hsq_le
        _ = (D.card - 1) * (W.card * W.card) := by ring
    have hlhs : (D.card * (D.card - 1)) ^ 2 = (D.card - 1) * (D.card * D.card * (D.card - 1)) := by ring
    rw [hlhs] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hpos

end DensityAndMoore

/-! ### Section 4: Impossibility of `Δ(G) ≤ 4` and All `r`-Regular Graphs (`r ≥ 3`) (Proposition 4.8) -/

section MaxDegFour

variable {G : SimpleGraph V}

/-- Helper: if `z ∈ C_e \ {x}` has NO edge to `C_f`, there exists `w ∈ C_f \ {y}` such that
    `(z, w)` is a valid pair for `(d, e, f, a, b, x, y)`. -/
lemma exists_valid_pair_for_z_unadj [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e f a b x y z : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x) (hfy : G.Adj f y) (hby : G.Adj b y)
    (_hez : G.Adj e z) (_hzx : z ≠ x)
    (hz_no_f : ∀ v, G.Adj f v → ¬G.Adj z v) :
    ∃ w, G.Adj f w ∧ w ≠ y ∧ ¬G.Adj z w ∧ ¬G.Adj x w ∧ ¬G.Adj y z ∧
      ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w := by
  have hxy_not : ¬G.Adj x y :=
    (outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hdf hda hdb hab hex hax hfy hby).2
  obtain ⟨u₀, v₀, heu₀, hfv₀, hu₀v₀⟩ :=
    no_gap_g7 hg hdeg hwvc heff hdD heD hfD hde hdf hef hda hdb hab hex hax hfy hby
  have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₀ ∧ v = v₀ :=
    fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hfD hef heu heu₀ hfv hfv₀ huv hu₀v₀
  have hu0z : u₀ ≠ z := fun h => hz_no_f v₀ hfv₀ (h ▸ hu₀v₀)
  by_cases hu0x : u₀ = x
  · subst u₀
    have hv0y : v₀ ≠ y := fun h => hxy_not (h ▸ hu₀v₀)
    have hCf_pos : 0 < (((G.neighborFinset f).erase y).erase v₀).card := by
      have hy_mem : y ∈ G.neighborFinset f := (SimpleGraph.mem_neighborFinset G _ _).mpr hfy
      have hv0_mem : v₀ ∈ (G.neighborFinset f).erase y :=
        Finset.mem_erase.mpr ⟨hv0y, (SimpleGraph.mem_neighborFinset G _ _).mpr hfv₀⟩
      rw [Finset.card_erase_of_mem hv0_mem, Finset.card_erase_of_mem hy_mem,
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg f; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hCf_pos
    have hwv0 := (Finset.mem_erase.mp hw).1
    have hwy := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hfw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    exact ⟨w, hfw, hwy, hz_no_f w hfw,
      fun h => hwv0 (huniq x w hex hfw h).2,
      fun h => hz_no_f y hfy h.symm,
      fun u v heu hfv huv => Or.inl (huniq u v heu hfv huv).1⟩
  · by_cases hv0y : v₀ = y
    · subst v₀
      have hCf_pos : 0 < ((G.neighborFinset f).erase y).card := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy),
          SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg f; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hCf_pos
      have hwy := (Finset.mem_erase.mp hw).1
      have hfw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
      exact ⟨w, hfw, hwy, hz_no_f w hfw,
        fun h => hu0x (huniq x w hex hfw h).1.symm,
        fun h => hz_no_f y hfy h.symm,
        fun u v heu hfv huv => Or.inr (Or.inr (Or.inl (huniq u v heu hfv huv).2))⟩
    · exact ⟨v₀, hfv₀, hv0y, hz_no_f v₀ hfv₀,
        fun h => hu0x (huniq x v₀ hex hfv₀ h).1.symm,
        fun h => hz_no_f y hfy h.symm,
        fun u v heu hfv huv => Or.inr (Or.inr (Or.inr (huniq u v heu hfv huv).2))⟩

/-- Key degree-5 forcing lemma: if `a ∈ C_d`, `x ∈ C_e` (`a ~ x`), and `z ∈ C_e \ {x}` has NO
    neighbor in `C_h` for any `h ∈ E_a \ {e}`, then `G.degree z ≥ 5`. -/
lemma empty_Az_forces_deg_ge_5 [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e a x z : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x)
    (hez : G.Adj e z) (hzx : z ≠ x)
    (hAz_empty : ∀ h ∈ D, h ≠ d → h ≠ e → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z u) :
    5 ≤ G.degree z := by
  classical
  -- For any b ∈ C_d \ {a}, let Bb(b) = {f ∈ E_b : z has an edge to C_f}. Show |Bb(b)| ≥ 2!
  let Bb (b : V) : Finset V :=
    D.filter (fun f => f ≠ d ∧ f ≠ e ∧ (∃ y, G.Adj f y ∧ G.Adj b y) ∧ (∃ w, G.Adj f w ∧ G.Adj z w))
  have hBb_ge2 : ∀ b ∈ (G.neighborFinset d).erase a, 2 ≤ (Bb b).card := by
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hdb : G.Adj d b := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb).2
    -- Helper: for any f ∈ E_b \ Bb(b), three_center_exchange gives h ∈ Bb(b) with deg(h)=3, b~t, z~u, t≠u!
    have hstep : ∀ {f y}, f ∈ D → f ≠ d → G.Adj f y → G.Adj b y → f ∉ Bb b →
        ∃ h ∈ Bb b, G.degree h = 3 ∧ ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ G.Adj b t ∧ G.Adj z u := by
      intro f y hfD hfd hfy hby hfnot
      have ⟨hef, _⟩ :=
        outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hfd.symm hda hdb hba.symm hex hax hfy hby
      have hz_no_f : ∀ v, G.Adj f v → ¬G.Adj z v := fun v hfv hzv =>
        hfnot (Finset.mem_filter.mpr ⟨hfD, hfd, hef.symm, ⟨y, hfy, hby⟩, ⟨v, hfv, hzv⟩⟩)
      obtain ⟨w, hfw, hwy, hzw, hxw, hyz, hcov⟩ :=
        exists_valid_pair_for_z_unadj hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef
          hda hdb hba.symm hex hax hfy hby hez hzx hz_no_f
      obtain ⟨h, hhD, hhd, hhe, _, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hab_t, hzu, _⟩ :=
        three_center_exchange_g7 hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef
          hda hdb hba.symm hex hax hfy hby hez hzx hfw hwy hzw hxw hyz hcov
      have hbt : G.Adj b t := hab_t.resolve_left fun hat =>
        hAz_empty h hhD hhd hhe ⟨t, hht, hat⟩ u hhu hzu
      exact ⟨h, Finset.mem_filter.mpr ⟨hhD, hhd, hhe, ⟨t, hht, hbt⟩, ⟨u, hhu, hzu⟩⟩,
        hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hzu⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨f₁, hf₁D, f₂, hf₂D, hf₁d, hf₂d, hf12, y₁, y₂, hf₁y₁, hf₂y₂, hby₁, hby₂⟩ :=
      exists_two_outside_blocks hg hdeg heff hdD hdb
    -- At least one of f₁, f₂ is NOT in Bb(b) (since |Bb(b)| ≤ 1 and f₁ ≠ f₂)
    obtain ⟨f_out, hf_outD, hf_outd, y_out, hf_outy, hby_out, hf_out_not⟩ :
        ∃ f ∈ D, f ≠ d ∧ ∃ y, G.Adj f y ∧ G.Adj b y ∧ f ∉ Bb b := by
      by_cases h1 : f₁ ∈ Bb b
      · have h2 : f₂ ∉ Bb b := fun h2 => by
          have : 2 ≤ (Bb b).card := Finset.one_lt_card.mpr ⟨f₁, h1, f₂, h2, hf12⟩
          omega
        exact ⟨f₂, hf₂D, hf₂d, y₂, hf₂y₂, hby₂, h2⟩
      · exact ⟨f₁, hf₁D, hf₁d, y₁, hf₁y₁, hby₁, h1⟩
    obtain ⟨f₀, hf₀Bb, _, t₀, u₀, v₀, hf₀t₀, hf₀u₀, hf₀v₀, htu₀, htv₀, huv₀, hbt₀, hzu₀⟩ :=
      hstep hf_outD hf_outd hf_outy hby_out hf_out_not
    have hf₀D := (Finset.mem_filter.mp hf₀Bb).1
    have hf₀d := (Finset.mem_filter.mp hf₀Bb).2.1
    have hf₀e := (Finset.mem_filter.mp hf₀Bb).2.2.1
    -- Now (z, v₀) is a valid pair for (d, e, f₀, a, b, x, t₀) because the unique C_e--C_{f₀} edge is z ~ u₀!
    have huniq_f0 : ∀ u v, G.Adj e u → G.Adj f₀ v → G.Adj u v → u = z ∧ v = u₀ :=
      fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hf₀D hf₀e.symm heu hez hfv hf₀u₀ huv hzu₀
    obtain ⟨h', hh'D, hh'd, hh'e, hh'f0, _, t', u', _, hh't', hh'u', _, _, _, _, hab_t', hzu', _⟩ :=
      three_center_exchange_g7 hg hdeg hwvc heff hdD heD hf₀D hde hf₀d.symm hf₀e.symm
        hda hdb hba.symm hex hax hf₀t₀ hbt₀ hez hzx hf₀v₀ htv₀.symm
        (fun h => huv₀ (huniq_f0 z v₀ hez hf₀v₀ h).2.symm)
        (fun h => hzx (huniq_f0 x v₀ hex hf₀v₀ h).1.symm)
        (fun h => htu₀ (huniq_f0 z t₀ hez hf₀t₀ h.symm).2)
        (fun u v heu hfv huv => Or.inr (Or.inl (huniq_f0 u v heu hfv huv).1))
    have hbt' : G.Adj b t' := hab_t'.resolve_left fun hat' =>
      hAz_empty h' hh'D hh'd hh'e ⟨t', hh't', hat'⟩ u' hh'u' hzu'
    have hh'Bb : h' ∈ Bb b := Finset.mem_filter.mpr ⟨hh'D, hh'd, hh'e, ⟨t', hh't', hbt'⟩, ⟨u', hh'u', hzu'⟩⟩
    have h2 : 2 ≤ (Bb b).card := Finset.one_lt_card.mpr ⟨f₀, hf₀Bb, h', hh'Bb, hh'f0.symm⟩
    omega
  -- The sets Bb(b) for distinct b ∈ C_d \ {a} are pairwise disjoint (≤ 1 edge between C_d and C_f)
  let Bunion : Finset V := ((G.neighborFinset d).erase a).biUnion Bb
  have hpw_Bb : Set.PairwiseDisjoint (↑((G.neighborFinset d).erase a) : Set V) Bb := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hdb₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb₁).2
    have hdb₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb₂).2
    have hfD := (Finset.mem_filter.mp hf₁).1
    have hfd := (Finset.mem_filter.mp hf₁).2.1
    obtain ⟨y₁, hfy₁, hb₁y₁⟩ := (Finset.mem_filter.mp hf₁).2.2.2.1
    obtain ⟨y₂, hfy₂, hb₂y₂⟩ := (Finset.mem_filter.mp hf₂).2.2.2.1
    exact hne (efficientDom_block_at_most_one_edge hg heff hdD hfD hfd.symm hdb₁ hdb₂ hfy₁ hfy₂ hb₁y₁ hb₂y₂).1
  have hBunion_ge : 4 ≤ Bunion.card := by
    rw [Finset.card_biUnion hpw_Bb]
    have hCd_rem : 2 ≤ ((G.neighborFinset d).erase a).card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hda),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg d; omega
    calc 4 ≤ 2 * ((G.neighborFinset d).erase a).card := by omega
      _ = ∑ _b ∈ (G.neighborFinset d).erase a, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ b ∈ (G.neighborFinset d).erase a, (Bb b).card := Finset.sum_le_sum hBb_ge2
  -- Map each f ∈ Bunion to a neighbor w_f ∈ C_f of z; all lie in (N(z).erase e) and are distinct!
  have hpick_ex : ∀ f : V, ∃ w : V, f ∈ Bunion → G.Adj f w ∧ G.Adj z w := by
    intro f
    by_cases hf : f ∈ Bunion
    · rcases Finset.mem_biUnion.mp hf with ⟨_, _, hfBb⟩
      obtain ⟨w, hfw, hzw⟩ := (Finset.mem_filter.mp hfBb).2.2.2.2
      exact ⟨w, fun _ => ⟨hfw, hzw⟩⟩
    · exact ⟨e, fun h => (hf h).elim⟩
  choose wf hwf using hpick_ex
  have hwf_inj : Set.InjOn wf Bunion := by
    intro f₁ hf₁ f₂ hf₂ heq
    by_contra hne
    rcases Finset.mem_biUnion.mp hf₁ with ⟨_, _, hf₁Bb⟩
    rcases Finset.mem_biUnion.mp hf₂ with ⟨_, _, hf₂Bb⟩
    exact efficientDom_closed_disjoint heff (Finset.mem_filter.mp hf₁Bb).1 (Finset.mem_filter.mp hf₂Bb).1 hne
      (Or.inr (hwf f₁ hf₁).1) (Or.inr (hwf f₂ hf₂).1) heq
  have hwf_sub : Bunion.image wf ⊆ (G.neighborFinset z).erase e := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
    rcases Finset.mem_biUnion.mp hf with ⟨_, _, hfBb⟩
    have hfD := (Finset.mem_filter.mp hfBb).1
    have hfe := (Finset.mem_filter.mp hfBb).2.2.1
    refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G _ _).mpr (hwf f hf).2⟩
    exact efficientDom_closed_disjoint heff hfD heD hfe (Or.inr (hwf f hf).1) (Or.inl rfl)
  have hle := Finset.card_le_card hwf_sub
  rw [Finset.card_image_of_injOn hwf_inj,
    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hez.symm),
    SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

/-- Under `Δ(G) ≤ 4`, every efficient dominating set `D` of a well-ve-covered graph (`δ ≥ 3, g ≥ 7`)
    forces `G` to be strictly `(3, 4)`-biregular: `deg ≡ 3` on `D` and `deg ≡ 4` on `V \ D`. -/
lemma max_deg_le_4_biregular [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg_lo : ∀ v : V, 3 ≤ G.degree v)
    (hdeg_hi : ∀ v : V, G.degree v ≤ 4)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    (∀ h ∈ D, G.degree h = 3) ∧ (∀ u : V, u ∉ D → G.degree u = 4) := by
  classical
  have hpair : ∀ {d e a x}, d ∈ D → e ∈ D → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
      G.degree e = 3 ∧ G.degree a = 4 := by
    intro d e a x hdD heD hde hda hex hax
    -- Every z ∈ C_e \ {x} has deg(z) ≤ 4 < 5, so empty_Az_forces_deg_ge_5 gives h_z ∈ E_a \ {e} hit by z!
    let Zset : Finset V := (G.neighborFinset e).erase x
    let Ea_rem : Finset V :=
      D.filter (fun h => h ≠ d ∧ h ≠ e ∧ ∃ t, G.Adj h t ∧ G.Adj a t)
    have hphi_ex : ∀ z : V, ∃ h : V, z ∈ Zset → h ∈ Ea_rem ∧ ∃ u, G.Adj h u ∧ G.Adj z u := by
      intro z
      by_cases hz : z ∈ Zset
      · have hzx := (Finset.mem_erase.mp hz).1
        have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz).2
        have hnot_empty : ¬(∀ h ∈ D, h ≠ d → h ≠ e → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z u) := by
          intro hemp
          have h5 := empty_Az_forces_deg_ge_5 hg hdeg_lo hwvc heff hdD heD hde hda hex hax hez hzx hemp
          have h4 := hdeg_hi z
          omega
        push Not at hnot_empty
        obtain ⟨h, hhD, hhd, hhe, ht, u, hhu, hzu⟩ := hnot_empty
        exact ⟨h, fun _ => ⟨Finset.mem_filter.mpr ⟨hhD, hhd, hhe, ht⟩, u, hhu, hzu⟩⟩
      · exact ⟨d, fun h => (hz h).elim⟩
    choose phi hphi using hphi_ex
    have hphi_inj : Set.InjOn phi Zset := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁).2
      have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂).2
      obtain ⟨h1mem, u₁, hhu₁, hzu₁⟩ := hphi z₁ hz₁
      obtain ⟨_, u₂, hhu₂, hzu₂⟩ := hphi z₂ hz₂
      have hh₁D := (Finset.mem_filter.mp h1mem).1
      have hh₁e := (Finset.mem_filter.mp h1mem).2.2.1
      have hhu₂' : G.Adj (phi z₁) u₂ := by rw [heq]; exact hhu₂
      exact (efficientDom_block_at_most_one_edge hg heff heD hh₁D hh₁e.symm hez₁ hez₂ hhu₁ hhu₂' hzu₁ hzu₂).1
    have hZ_le_Ea : Zset.card ≤ Ea_rem.card := by
      calc Zset.card = (Zset.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
        _ ≤ Ea_rem.card := Finset.card_le_card (by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨z, hz, rfl⟩; exact (hphi z hz).1)
    -- Bound Ea_rem.card ≤ deg(a) - 2 (injectively map each h ∈ Ea_rem to t_h ∈ (N(a).erase d).erase x)
    have ht_ex : ∀ h : V, ∃ t : V, h ∈ Ea_rem → G.Adj h t ∧ G.Adj a t := by
      intro h
      by_cases hh : h ∈ Ea_rem
      · obtain ⟨t, hht, hat⟩ := (Finset.mem_filter.mp hh).2.2.2
        exact ⟨t, fun _ => ⟨hht, hat⟩⟩
      · exact ⟨a, fun h' => (hh h').elim⟩
    choose tf htf using ht_ex
    have htf_inj : Set.InjOn tf Ea_rem := by
      intro h₁ hh₁ h₂ hh₂ heq
      by_contra hne
      exact efficientDom_closed_disjoint heff (Finset.mem_filter.mp hh₁).1 (Finset.mem_filter.mp hh₂).1 hne
        (Or.inr (htf h₁ hh₁).1) (Or.inr (htf h₂ hh₂).1) heq
    have htf_sub : Ea_rem.image tf ⊆ ((G.neighborFinset a).erase d).erase x := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨h, hh, rfl⟩
      have hhD := (Finset.mem_filter.mp hh).1
      have hhd := (Finset.mem_filter.mp hh).2.1
      have hhe := (Finset.mem_filter.mp hh).2.2.1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G _ _).mpr (htf h hh).2⟩⟩
      · exact efficientDom_closed_disjoint heff hhD heD hhe (Or.inr (htf h hh).1) (Or.inr hex)
      · exact efficientDom_closed_disjoint heff hhD hdD hhd (Or.inr (htf h hh).1) (Or.inl rfl)
    have hEa_le : Ea_rem.card ≤ G.degree a - 2 := by
      have hle := Finset.card_le_card htf_sub
      have hd_mem : d ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G _ _).mpr hda.symm
      have hx_mem : x ∈ (G.neighborFinset a).erase d :=
        Finset.mem_erase.mpr ⟨efficientDom_closed_disjoint heff heD hdD hde.symm (Or.inr hex) (Or.inl rfl),
          (SimpleGraph.mem_neighborFinset G _ _).mpr hax⟩
      rw [Finset.card_image_of_injOn htf_inj, Finset.card_erase_of_mem hx_mem,
        Finset.card_erase_of_mem hd_mem, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle
    have hZ_eq : Zset.card = G.degree e - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hlo_e := hdeg_lo e
    have hhi_a := hdeg_hi a
    omega
  constructor
  · intro e heD
    have hpos : 0 < (G.neighborFinset e).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg_lo e; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hex := (SimpleGraph.mem_neighborFinset G _ _).mp hx
    obtain ⟨d, hdD, hde, a, hda, hxa⟩ := exists_outside_block hg hdeg_lo heff heD hex
    exact (hpair hdD heD hde hda hex hxa.symm).1
  · intro a haD
    obtain ⟨d, hdD, ha_or, _⟩ := efficientDom_exists_center heff a
    have hda : G.Adj d a := ha_or.resolve_left (fun h => haD (h ▸ hdD))
    obtain ⟨e, heD, hed, x, hex, hax⟩ := exists_outside_block hg hdeg_lo heff hdD hda
    exact (hpair hdD heD hed.symm hda hex hax).2

/-- **Proposition 4.8 — Impossibility of `Δ(G) ≤ 4`:**
    No finite nonempty well-ve-covered graph `G` with `3 ≤ δ(G) ≤ Δ(G) ≤ 4` and
    `g(G) ≥ 7` admits an efficient dominating set. -/
theorem no_max_deg_le_4_girth_7_efficient_dom [DecidableRel G.Adj]
    [Nonempty V]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg_lo : ∀ v : V, 3 ≤ G.degree v)
    (hdeg_hi : ∀ v : V, G.degree v ≤ 4)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) : False := by
  classical
  have ⟨hdeg_D, hdeg_W⟩ := max_deg_le_4_biregular hg hdeg_lo hdeg_hi hwvc heff
  -- Pick any center d ∈ D and write C_d = {a, b, c} (distinct since deg(d) = 3)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨d, hdD, _, _⟩ := efficientDom_exists_center heff v₀
  have hdeg_d : G.degree d = 3 := hdeg_D d hdD
  have hCd3 : (G.neighborFinset d).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_d]
  obtain ⟨a, b, c, hab, hac, hbc, hCd⟩ := Finset.card_eq_three.mp hCd3
  have hda : G.Adj d a := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hCd]; simp)
  have hdb : G.Adj d b := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hCd]; simp)
  have hdc : G.Adj d c := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hCd]; simp)
  -- Helper: for any s ∈ C_d, E(s) = {h ∈ D \ {d} : s has a neighbor in C_h} has cardinality 3 (= deg(s) - 1)!
  let Eblk (s : V) : Finset V := D.filter (fun h => h ≠ d ∧ ∃ t, G.Adj h t ∧ G.Adj s t)
  have hEblk_card : ∀ s, G.Adj d s → (Eblk s).card = 3 := by
    intro s hds
    have hsD : s ∉ D := fun h => heff.1 d hdD s h hds
    have hdegs : G.degree s = 4 := hdeg_W s hsD
    have hrem : ((G.neighborFinset s).erase d).card = 3 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hds.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdegs]
    -- Bijection between (N(s).erase d) and Eblk s via center(x)
    have hctr_ex : ∀ x : V, ∃ h : V, x ∈ (G.neighborFinset s).erase d → h ∈ Eblk s ∧ G.Adj h x := by
      intro x
      by_cases hx : x ∈ (G.neighborFinset s).erase d
      · have hxd := (Finset.mem_erase.mp hx).1
        have hsx := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx).2
        obtain ⟨h, hhD, hx_or, _⟩ := efficientDom_exists_center heff x
        rcases hx_or with hxh | hhx
        · exfalso; exact hxd (hxh.trans (heff.2.2 s hsD d hdD h hhD hds (hxh ▸ hsx.symm)).symm)
        · have hhd : h ≠ d := fun h' => no_cycle3 (hg.trans' (by decide)) hds hsx (h' ▸ hhx).symm
          exact ⟨h, fun _ => ⟨Finset.mem_filter.mpr ⟨hhD, hhd, x, hhx, hsx⟩, hhx⟩⟩
      · exact ⟨d, fun h => (hx h).elim⟩
    choose ctr hctr using hctr_ex
    have hbij : ((G.neighborFinset s).erase d).card = (Eblk s).card := by
      apply Finset.card_bij (fun x _ => ctr x)
      · intro x hx; exact (hctr x hx).1
      · intro x₁ hx₁ x₂ hx₂ heq
        have hsx₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₁).2
        have hsx₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₂).2
        have ⟨h1mem, hh₁x₁⟩ := hctr x₁ hx₁
        have ⟨_, hh₂x₂⟩ := hctr x₂ hx₂
        have hh₁D := (Finset.mem_filter.mp h1mem).1
        have hh₁d := (Finset.mem_filter.mp h1mem).2.1
        have hh₁x₂ : G.Adj (ctr x₁) x₂ := by rw [heq]; exact hh₂x₂
        exact (efficientDom_block_at_most_one_edge hg heff hdD hh₁D hh₁d.symm hds hds hh₁x₁ hh₁x₂ hsx₁ hsx₂).2
      · intro h hh
        have hhD := (Finset.mem_filter.mp hh).1
        have hhd := (Finset.mem_filter.mp hh).2.1
        obtain ⟨t, hht, hst⟩ := (Finset.mem_filter.mp hh).2.2
        have htd : t ≠ d := efficientDom_closed_disjoint heff hhD hdD hhd (Or.inr hht) (Or.inl rfl)
        have ht_mem : t ∈ (G.neighborFinset s).erase d :=
          Finset.mem_erase.mpr ⟨htd, (SimpleGraph.mem_neighborFinset G _ _).mpr hst⟩
        refine ⟨t, ht_mem, ?_⟩
        have ⟨hcmem, hct⟩ := hctr t ht_mem
        have htD : t ∉ D := fun h' => heff.1 h hhD t h' hht
        exact heff.2.2 t htD (ctr t) (Finset.mem_filter.mp hcmem).1 h hhD hct hht
    omega
  -- Pick e₁ ∈ Eblk a (a ~ x₁ ∈ C_{e₁}), write C_{e₁} = {x₁, z₁, z₂}
  obtain ⟨e₁, he₁D, he₁d, x₁, he₁x₁, hax₁⟩ := exists_outside_block hg hdeg_lo heff hdD hda
  have hCe1_card : ((G.neighborFinset e₁).erase x₁).card = 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr he₁x₁),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_D e₁ he₁D]
  obtain ⟨z₁, z₂, hz12, hCe1_rem⟩ := Finset.card_eq_two.mp hCe1_card
  have hz₁_mem : z₁ ∈ (G.neighborFinset e₁).erase x₁ := by rw [hCe1_rem]; simp
  have hz₂_mem : z₂ ∈ (G.neighborFinset e₁).erase x₁ := by rw [hCe1_rem]; simp
  have hz₁x₁ : z₁ ≠ x₁ := (Finset.mem_erase.mp hz₁_mem).1
  have he₁z₁ : G.Adj e₁ z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁_mem).2
  have hz₂x₁ : z₂ ≠ x₁ := (Finset.mem_erase.mp hz₂_mem).1
  have he₁z₂ : G.Adj e₁ z₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂_mem).2
  -- By empty_Az_forces_deg_ge_5 (and Δ ≤ 4), each of z₁, z₂ hits a block in (Eblk a).erase e₁ (size 2)!
  have hit_Ea : ∀ z, G.Adj e₁ z → z ≠ x₁ →
      ∃ h ∈ (Eblk a).erase e₁, ∃ u, G.Adj h u ∧ G.Adj z u := by
    intro z hez hzx
    have hne : ¬(∀ h ∈ D, h ≠ d → h ≠ e₁ → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z u) := by
      intro hemp
      have h5 := empty_Az_forces_deg_ge_5 hg hdeg_lo hwvc heff hdD he₁D he₁d.symm hda he₁x₁ hax₁ hez hzx hemp
      have h4 := hdeg_hi z; omega
    push Not at hne
    obtain ⟨h, hhD, hhd, hhe₁, ht, u, hhu, hzu⟩ := hne
    exact ⟨h, Finset.mem_erase.mpr ⟨hhe₁, Finset.mem_filter.mpr ⟨hhD, hhd, ht⟩⟩, u, hhu, hzu⟩
  obtain ⟨e₂, he₂mem, u₂, he₂u₂, hz₁u₂⟩ := hit_Ea z₁ he₁z₁ hz₁x₁
  obtain ⟨e₃, he₃mem, u₃, he₃u₃, hz₂u₃⟩ := hit_Ea z₂ he₁z₂ hz₂x₁
  have he₂e₁ : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂mem).1
  have he₂D : e₂ ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp he₂mem).2).1
  have he₂d : e₂ ≠ d := (Finset.mem_filter.mp (Finset.mem_erase.mp he₂mem).2).2.1
  obtain ⟨t₂, he₂t₂, hat₂⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp he₂mem).2).2.2
  have he₃e₁ : e₃ ≠ e₁ := (Finset.mem_erase.mp he₃mem).1
  have he₃D : e₃ ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp he₃mem).2).1
  have he23 : e₂ ≠ e₃ := by
    intro heq; subst heq
    exact hz12 (efficientDom_block_at_most_one_edge hg heff he₁D he₂D he₂e₁.symm he₁z₁ he₁z₂ he₂u₂ he₃u₃ hz₁u₂ hz₂u₃).1
  -- Since |(Eblk a).erase e₁| = 2, (Eblk a).erase e₁ = {e₂, e₃}, so e₂ is the UNIQUE block in (Eblk a).erase e₁ hit by z₁!
  have hEa_rem_eq : (Eblk a).erase e₁ = {e₂, e₃} := by
    have hsub : ({e₂, e₃} : Finset V) ⊆ (Eblk a).erase e₁ := by
      intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl; exact he₂mem; exact he₃mem
    have hcard : ((Eblk a).erase e₁).card ≤ ({e₂, e₃} : Finset V).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₁D, he₁d, x₁, he₁x₁, hax₁⟩),
        hEblk_card a hda, Finset.card_pair he23]
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hz₁_Aa_uniq : ∀ h ∈ D, h ≠ d → h ≠ e₁ → (∃ t, G.Adj h t ∧ G.Adj a t) →
      ∀ u, G.Adj h u → G.Adj z₁ u → h = e₂ := by
    intro h hhD hhd hhe₁ ht u hhu hzu
    have hmem : h ∈ (Eblk a).erase e₁ := Finset.mem_erase.mpr ⟨hhe₁, Finset.mem_filter.mpr ⟨hhD, hhd, ht⟩⟩
    rw [hEa_rem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exfalso
      exact hz12 (efficientDom_block_at_most_one_edge hg heff he₁D he₃D he₃e₁.symm he₁z₁ he₁z₂ hhu he₃u₃ hzu hz₂u₃).1
  -- Inside C_{e₂} (deg = 3): t₂ ≠ u₂ (else 5-cycle a-x₁-e₁-z₁-u₂-a!), so let C_{e₂} = {t₂, u₂, v₂}!
  have ht₂u₂ : t₂ ≠ u₂ := by
    intro heq; subst heq
    exact no_cycle5 (hg.trans' (by decide)) hax₁ he₁x₁.symm he₁z₁ hz₁u₂ hat₂.symm
      (efficientDom_closed_disjoint heff hdD he₁D he₁d.symm (Or.inr hda) (Or.inl rfl))
      (efficientDom_closed_disjoint heff hdD he₁D he₁d.symm (Or.inr hda) (Or.inr he₁z₁))
      hz₁x₁.symm
      (efficientDom_closed_disjoint heff he₁D he₂D he₂e₁.symm (Or.inr he₁x₁) (Or.inr he₂t₂))
      (efficientDom_closed_disjoint heff he₁D he₂D he₂e₁.symm (Or.inl rfl) (Or.inr he₂t₂))
  have hCe2_rem : (((G.neighborFinset e₂).erase t₂).erase u₂).card = 1 := by
    have ht2m : t₂ ∈ G.neighborFinset e₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr he₂t₂
    have hu2m : u₂ ∈ (G.neighborFinset e₂).erase t₂ :=
      Finset.mem_erase.mpr ⟨ht₂u₂.symm, (SimpleGraph.mem_neighborFinset G _ _).mpr he₂u₂⟩
    rw [Finset.card_erase_of_mem hu2m, Finset.card_erase_of_mem ht2m,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_D e₂ he₂D]
  obtain ⟨v₂, hv₂mem⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset e₂).erase t₂).erase u₂).card)
  have hv₂u₂ : v₂ ≠ u₂ := (Finset.mem_erase.mp hv₂mem).1
  have hv₂t₂ : v₂ ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂mem).2).1
  have he₂v₂ : G.Adj e₂ v₂ := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂mem).2).2
  have hCe2_eq : G.neighborFinset e₂ = {t₂, u₂, v₂} :=
    neighborFinset_eq_triple_of_deg_three (hdeg_D e₂ he₂D) he₂t₂ he₂u₂ he₂v₂ ht₂u₂ hv₂t₂.symm hv₂u₂.symm
  -- Helper: if e₂ is the blocked center of three_center_exchange for z₁ and w ∈ C_f, then v₂ ~ w!
  have he2_hits_v2 : ∀ {t' u' v' w}, G.Adj e₂ t' → G.Adj e₂ u' → G.Adj e₂ v' →
      t' ≠ u' → t' ≠ v' → u' ≠ v' → G.Adj a t' → G.Adj z₁ u' → G.Adj w v' → G.Adj v₂ w := by
    intro t' u' v' w ht' hu' hv' htu' htv' huv' hat' hz₁u' hwv'
    have ht'_eq : t' = t₂ := (efficientDom_block_at_most_one_edge hg heff hdD he₂D he₂d.symm hda hda ht' he₂t₂ hat' hat₂).2
    have hu'_eq : u' = u₂ := (efficientDom_block_at_most_one_edge hg heff he₁D he₂D he₂e₁.symm he₁z₁ he₁z₁ hu' he₂u₂ hz₁u' hz₁u₂).2
    have hv'_mem : v' ∈ G.neighborFinset e₂ := (SimpleGraph.mem_neighborFinset G _ _).mpr hv'
    rw [hCe2_eq] at hv'_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_mem
    rcases hv'_mem with rfl | rfl | rfl
    · exact (htv' ht'_eq).elim
    · exact (huv' hu'_eq).elim
    · exact hwv'.symm
  -- Symmetric lemma for any s ∈ {b, c} (i.e. s ∈ C_d \ {a}):
  let Hits (s u : V) : Finset V := (Eblk s).filter (fun f => ∃ w, G.Adj f w ∧ G.Adj u w)
  have hsym_bound : ∀ s, G.Adj d s → s ≠ a →
      ((Hits s z₁).card = 0 → 3 ≤ (Hits s v₂).card) ∧
      ((Hits s z₁).card = 1 → 2 ≤ (Hits s v₂).card) := by
    intro s hds hsa
    constructor
    · -- Case |Hits s z₁| = 0 -> v₂ hits ALL 3 blocks of Eblk s!
      intro h0
      have hsub : Eblk s ⊆ Hits s v₂ := by
        intro f hf
        have hfD := (Finset.mem_filter.mp hf).1
        have hfd := (Finset.mem_filter.mp hf).2.1
        obtain ⟨y, hfy, hsy⟩ := (Finset.mem_filter.mp hf).2.2
        have ⟨hef, _⟩ := outside_blocks_distinct_and_nonadj hg heff hdD he₁D hfD he₁d.symm hfd.symm hda hds hsa.symm he₁x₁ hax₁ hfy hsy
        have hz_no_f : ∀ v, G.Adj f v → ¬G.Adj z₁ v := fun v hfv hzv => by
          have : f ∈ Hits s z₁ := Finset.mem_filter.mpr ⟨hf, v, hfv, hzv⟩
          have : 0 < (Hits s z₁).card := Finset.card_pos.mpr ⟨f, this⟩
          omega
        obtain ⟨w, hfw, hwy, hzw, hxw, hyz, hcov⟩ :=
          exists_valid_pair_for_z_unadj hg hdeg_lo hwvc heff hdD he₁D hfD he₁d.symm hfd.symm hef
            hda hds hsa.symm he₁x₁ hax₁ hfy hsy he₁z₁ hz₁x₁ hz_no_f
        obtain ⟨h, hhD, hhd, hhe₁, _, _, t', u', v', hht', hhu', hhv', htu', htv', huv', hab_t', hzu', hwv'⟩ :=
          three_center_exchange_g7 hg hdeg_lo hwvc heff hdD he₁D hfD he₁d.symm hfd.symm hef
            hda hds hsa.symm he₁x₁ hax₁ hfy hsy he₁z₁ hz₁x₁ hfw hwy hzw hxw hyz hcov
        have hat' : G.Adj a t' := hab_t'.resolve_right fun hst' => by
          have hhE : h ∈ Eblk s := Finset.mem_filter.mpr ⟨hhD, hhd, t', hht', hst'⟩
          have : h ∈ Hits s z₁ := Finset.mem_filter.mpr ⟨hhE, u', hhu', hzu'⟩
          have : 0 < (Hits s z₁).card := Finset.card_pos.mpr ⟨h, this⟩
          omega
        have hhe2 : h = e₂ := hz₁_Aa_uniq h hhD hhd hhe₁ ⟨t', hht', hat'⟩ u' hhu' hzu'
        subst hhe2
        exact Finset.mem_filter.mpr ⟨hf, w, hfw, he2_hits_v2 hht' hhu' hhv' htu' htv' huv' hat' hzu' hwv'⟩
      have hcard := Finset.card_le_card hsub
      rw [hEblk_card s hds] at hcard
      exact hcard
    · -- Case |Hits s z₁| = 1 -> |Hits s v₂| ≥ 2!
      intro h1
      obtain ⟨f₁, hf₁_eq⟩ := Finset.card_eq_one.mp h1
      have hf₁Hit : f₁ ∈ Hits s z₁ := by rw [hf₁_eq]; simp
      have hf₁E : f₁ ∈ Eblk s := (Finset.mem_filter.mp hf₁Hit).1
      have hf₁D := (Finset.mem_filter.mp hf₁E).1
      have hf₁d := (Finset.mem_filter.mp hf₁E).2.1
      obtain ⟨y₁, hf₁y₁, hsy₁⟩ := (Finset.mem_filter.mp hf₁E).2.2
      obtain ⟨p₁, hf₁p₁, hz₁p₁⟩ := (Finset.mem_filter.mp hf₁Hit).2
      have ⟨he₁f₁, _⟩ := outside_blocks_distinct_and_nonadj hg heff hdD he₁D hf₁D he₁d.symm hf₁d.symm hda hds hsa.symm he₁x₁ hax₁ hf₁y₁ hsy₁
      -- Let Eblk s \ {f₁} = {f₂, f₃} (size 2)
      have hrem2 : ((Eblk s).erase f₁).card = 2 := by
        rw [Finset.card_erase_of_mem hf₁E, hEblk_card s hds]
      obtain ⟨f₂, f₃, hf23, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      -- Helper for f ∈ {f₂, f₃}: either f ∈ Hits s v₂, OR f₁ is the blocked center (giving q₁ ∈ C_{f₁} \ {y₁, p₁} hitting C_f)!
      have hfor_rem : ∀ f ∈ (Eblk s).erase f₁, f ∈ Hits s v₂ ∨
          (p₁ ≠ y₁ ∧ ∃ q, G.Adj f₁ q ∧ q ≠ y₁ ∧ q ≠ p₁ ∧ ∃ w, G.Adj f w ∧ G.Adj q w) := by
        intro f hfmem
        have hff₁ : f ≠ f₁ := (Finset.mem_erase.mp hfmem).1
        have hfE : f ∈ Eblk s := (Finset.mem_erase.mp hfmem).2
        have hfD := (Finset.mem_filter.mp hfE).1
        have hfd := (Finset.mem_filter.mp hfE).2.1
        obtain ⟨y, hfy, hsy⟩ := (Finset.mem_filter.mp hfE).2.2
        have ⟨he₁f, _⟩ := outside_blocks_distinct_and_nonadj hg heff hdD he₁D hfD he₁d.symm hfd.symm hda hds hsa.symm he₁x₁ hax₁ hfy hsy
        have hz_no_f : ∀ v, G.Adj f v → ¬G.Adj z₁ v := fun v hfv hzv => by
          have : f ∈ Hits s z₁ := Finset.mem_filter.mpr ⟨hfE, v, hfv, hzv⟩
          rw [hf₁_eq, Finset.mem_singleton] at this
          exact hff₁ this
        obtain ⟨w, hfw, hwy, hzw, hxw, hyz, hcov⟩ :=
          exists_valid_pair_for_z_unadj hg hdeg_lo hwvc heff hdD he₁D hfD he₁d.symm hfd.symm he₁f
            hda hds hsa.symm he₁x₁ hax₁ hfy hsy he₁z₁ hz₁x₁ hz_no_f
        obtain ⟨h, hhD, hhd, hhe₁, _, _, t', u', v', hht', hhu', hhv', htu', htv', huv', hab_t', hzu', hwv'⟩ :=
          three_center_exchange_g7 hg hdeg_lo hwvc heff hdD he₁D hfD he₁d.symm hfd.symm he₁f
            hda hds hsa.symm he₁x₁ hax₁ hfy hsy he₁z₁ hz₁x₁ hfw hwy hzw hxw hyz hcov
        rcases hab_t' with hat' | hst'
        · have hhe2 : h = e₂ := hz₁_Aa_uniq h hhD hhd hhe₁ ⟨t', hht', hat'⟩ u' hhu' hzu'
          subst hhe2
          exact Or.inl (Finset.mem_filter.mpr ⟨hfE, w, hfw, he2_hits_v2 hht' hhu' hhv' htu' htv' huv' hat' hzu' hwv'⟩)
        · have hhHit : h ∈ Hits s z₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hhD, hhd, t', hht', hst'⟩, u', hhu', hzu'⟩
          rw [hf₁_eq, Finset.mem_singleton] at hhHit
          subst hhHit
          have ht'_eq : t' = y₁ := (efficientDom_block_at_most_one_edge hg heff hdD hf₁D hf₁d.symm hds hds hht' hf₁y₁ hst' hsy₁).2
          have hu'_eq : u' = p₁ := (efficientDom_block_at_most_one_edge hg heff he₁D hf₁D he₁f₁ he₁z₁ he₁z₁ hhu' hf₁p₁ hzu' hz₁p₁).2
          right
          refine ⟨fun hpy => htu' (ht'_eq.trans (hpy.symm.trans hu'_eq.symm)),
            v', hhv', fun h => htv' (ht'_eq.trans h.symm), fun h => huv' (hu'_eq.trans h.symm), w, hfw, hwv'.symm⟩
      have hf₂m : f₂ ∈ (Eblk s).erase f₁ := by rw [hrem_eq]; simp
      have hf₃m : f₃ ∈ (Eblk s).erase f₁ := by rw [hrem_eq]; simp
      rcases hfor_rem f₂ hf₂m with hf2_v2 | ⟨hp1y1, q₂, hf₁q₂, hq2y1, hq2p1, w₂, hf₂w₂, hq2w2⟩
      · rcases hfor_rem f₃ hf₃m with hf3_v2 | ⟨hp1y1, q₃, hf₁q₃, hq3y1, hq3p1, _, _, _⟩
        · exact Finset.one_lt_card.mpr ⟨f₂, hf2_v2, f₃, hf3_v2, hf23⟩
        · -- p₁ ≠ y₁ -> (z₁, q₃) valid for f₁ -> v₂ ~ q₃ -> f₁ ∈ Hits s v₂!
          have huniq_f1 : ∀ u v, G.Adj e₁ u → G.Adj f₁ v → G.Adj u v → u = z₁ ∧ v = p₁ :=
            fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff he₁D hf₁D he₁f₁ heu he₁z₁ hfv hf₁p₁ huv hz₁p₁
          obtain ⟨h, hhD, hhd, hhe₁, hhf₁, _, t', u', v', hht', hhu', hhv', htu', htv', huv', hab_t', hzu', hqv'⟩ :=
            three_center_exchange_g7 hg hdeg_lo hwvc heff hdD he₁D hf₁D he₁d.symm hf₁d.symm he₁f₁
              hda hds hsa.symm he₁x₁ hax₁ hf₁y₁ hsy₁ he₁z₁ hz₁x₁ hf₁q₃ hq3y1
              (fun h => hq3p1 (huniq_f1 z₁ q₃ he₁z₁ hf₁q₃ h).2)
              (fun h => hz₁x₁ (huniq_f1 x₁ q₃ he₁x₁ hf₁q₃ h).1.symm)
              (fun h => hp1y1 (huniq_f1 z₁ y₁ he₁z₁ hf₁y₁ h.symm).2.symm)
              (fun u v heu hfv huv => Or.inr (Or.inl (huniq_f1 u v heu hfv huv).1))
          have hat' : G.Adj a t' := hab_t'.resolve_right fun hst' => by
            have : h ∈ Hits s z₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hhD, hhd, t', hht', hst'⟩, u', hhu', hzu'⟩
            rw [hf₁_eq, Finset.mem_singleton] at this; exact hhf₁ this
          have hhe2 : h = e₂ := hz₁_Aa_uniq h hhD hhd hhe₁ ⟨t', hht', hat'⟩ u' hhu' hzu'
          subst hhe2
          have hf1_v2 : f₁ ∈ Hits s v₂ :=
            Finset.mem_filter.mpr ⟨hf₁E, q₃, hf₁q₃, he2_hits_v2 hht' hhu' hhv' htu' htv' huv' hat' hzu' hqv'⟩
          exact Finset.one_lt_card.mpr ⟨f₁, hf1_v2, f₂, hf2_v2, (Finset.mem_erase.mp hf₂m).1.symm⟩
      · rcases hfor_rem f₃ hf₃m with hf3_v2 | ⟨_, q₃, hf₁q₃, hq3y1, hq3p1, w₃, hf₃w₃, hq3w3⟩
        · -- p₁ ≠ y₁ -> (z₁, q₂) valid for f₁ -> f₁ ∈ Hits s v₂, plus f₃ ∈ Hits s v₂!
          have huniq_f1 : ∀ u v, G.Adj e₁ u → G.Adj f₁ v → G.Adj u v → u = z₁ ∧ v = p₁ :=
            fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff he₁D hf₁D he₁f₁ heu he₁z₁ hfv hf₁p₁ huv hz₁p₁
          obtain ⟨h, hhD, hhd, hhe₁, hhf₁, _, t', u', v', hht', hhu', hhv', htu', htv', huv', hab_t', hzu', hqv'⟩ :=
            three_center_exchange_g7 hg hdeg_lo hwvc heff hdD he₁D hf₁D he₁d.symm hf₁d.symm he₁f₁
              hda hds hsa.symm he₁x₁ hax₁ hf₁y₁ hsy₁ he₁z₁ hz₁x₁ hf₁q₂ hq2y1
              (fun h => hq2p1 (huniq_f1 z₁ q₂ he₁z₁ hf₁q₂ h).2)
              (fun h => hz₁x₁ (huniq_f1 x₁ q₂ he₁x₁ hf₁q₂ h).1.symm)
              (fun h => hp1y1 (huniq_f1 z₁ y₁ he₁z₁ hf₁y₁ h.symm).2.symm)
              (fun u v heu hfv huv => Or.inr (Or.inl (huniq_f1 u v heu hfv huv).1))
          have hat' : G.Adj a t' := hab_t'.resolve_right fun hst' => by
            have : h ∈ Hits s z₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hhD, hhd, t', hht', hst'⟩, u', hhu', hzu'⟩
            rw [hf₁_eq, Finset.mem_singleton] at this; exact hhf₁ this
          have hhe2 : h = e₂ := hz₁_Aa_uniq h hhD hhd hhe₁ ⟨t', hht', hat'⟩ u' hhu' hzu'
          subst hhe2
          have hf1_v2 : f₁ ∈ Hits s v₂ :=
            Finset.mem_filter.mpr ⟨hf₁E, q₂, hf₁q₂, he2_hits_v2 hht' hhu' hhv' htu' htv' huv' hat' hzu' hqv'⟩
          exact Finset.one_lt_card.mpr ⟨f₁, hf1_v2, f₃, hf3_v2, (Finset.mem_erase.mp hf₃m).1.symm⟩
        · -- BOTH f₂ and f₃ hit by q₂ = q₃ (unique third vertex of C_{f₁}) -> A_s(p₁) = ∅ -> deg(p₁) ≥ 5!
          exfalso
          have hCf1 : G.neighborFinset f₁ = {y₁, p₁, q₂} :=
            neighborFinset_eq_triple_of_deg_three (hdeg_D f₁ hf₁D) hf₁y₁ hf₁p₁ hf₁q₂ hp1y1.symm hq2y1.symm hq2p1.symm
          have hq3_eq : q₃ = q₂ := by
            have hm : q₃ ∈ G.neighborFinset f₁ := (SimpleGraph.mem_neighborFinset G _ _).mpr hf₁q₃
            rw [hCf1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hq3y1 rfl).elim
            · exact (hq3p1 rfl).elim
            · rfl
          subst hq3_eq
          have hp1_empty : ∀ h ∈ D, h ≠ d → h ≠ f₁ → (∃ t, G.Adj h t ∧ G.Adj s t) → ∀ u, G.Adj h u → ¬G.Adj p₁ u := by
            intro h hhD hhd hhf₁ ht u hhu hp₁u
            have hmem : h ∈ (Eblk s).erase f₁ := Finset.mem_erase.mpr ⟨hhf₁, Finset.mem_filter.mpr ⟨hhD, hhd, ht⟩⟩
            rw [hrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact hq2p1 (efficientDom_block_at_most_one_edge hg heff hf₁D hhD hhf₁.symm hf₁q₂ hf₁p₁ hf₂w₂ hhu hq2w2 hp₁u).1
            · exact hq2p1 (efficientDom_block_at_most_one_edge hg heff hf₁D hhD hhf₁.symm hf₁q₂ hf₁p₁ hf₃w₃ hhu hq3w3 hp₁u).1
          have h5 := empty_Az_forces_deg_ge_5 hg hdeg_lo hwvc heff hdD hf₁D hf₁d.symm hds hf₁y₁ hsy₁ hf₁p₁ hp1y1 hp1_empty
          have h4 := hdeg_hi p₁
          omega
  -- Now count neighbors of z₁ and v₂ to get the contradiction!
  -- Helper: Eblk a, Eblk b, Eblk c are pairwise disjoint!
  have hE_disj : ∀ s₁ s₂, G.Adj d s₁ → G.Adj d s₂ → s₁ ≠ s₂ → Disjoint (Eblk s₁) (Eblk s₂) := by
    intro s₁ s₂ hds₁ hds₂ hne
    rw [Finset.disjoint_left]
    intro h hh₁ hh₂
    have hhD := (Finset.mem_filter.mp hh₁).1
    have hhd := (Finset.mem_filter.mp hh₁).2.1
    obtain ⟨t₁, hht₁, hs₁t₁⟩ := (Finset.mem_filter.mp hh₁).2.2
    obtain ⟨t₂, hht₂, hs₂t₂⟩ := (Finset.mem_filter.mp hh₂).2.2
    exact hne (efficientDom_block_at_most_one_edge hg heff hdD hhD hhd.symm hds₁ hds₂ hht₁ hht₂ hs₁t₁ hs₂t₂).1
  -- Helper: for any center h ∈ D \ {d} and any u ∈ C_h, 1 + |(Eblk a \ {h})∩hits(u)| + |Hits b u| + |Hits c u| ≤ deg(u)
  have hdeg_split : ∀ {h u}, h ∈ D → h ≠ d → G.Adj h u →
      (∀ t, G.Adj h t → G.Adj a t → t ≠ u) →
      1 + ((Eblk a).erase h |>.filter (fun f => ∃ w, G.Adj f w ∧ G.Adj u w)).card +
        (Hits b u).card + (Hits c u).card ≤ G.degree u := by
    intro h u hhD hhd hhu _
    let S1 := ((Eblk a).erase h).filter (fun f => ∃ w, G.Adj f w ∧ G.Adj u w)
    let S2 := Hits b u
    let S3 := Hits c u
    have hS12 : Disjoint S1 S2 := Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _))
      (Finset.filter_subset _ _) (hE_disj a b hda hdb hab)
    have hS13 : Disjoint S1 S3 := Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _))
      (Finset.filter_subset _ _) (hE_disj a c hda hdc hac)
    have hS23 : Disjoint S2 S3 := Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (hE_disj b c hdb hdc hbc)
    let Sunion : Finset V := S1 ∪ (S2 ∪ S3)
    have hScard : Sunion.card = S1.card + S2.card + S3.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS12, hS13⟩),
        Finset.card_union_of_disjoint hS23]
      omega
    have hpick : ∀ f : V, ∃ w : V, f ∈ Sunion → f ∈ D ∧ f ≠ h ∧ G.Adj f w ∧ G.Adj u w := by
      intro f
      by_cases hf : f ∈ Sunion
      · rcases Finset.mem_union.mp hf with hf1 | hf23
        · have hf_er := (Finset.mem_filter.mp hf1).1
          obtain ⟨w, hfw, huw⟩ := (Finset.mem_filter.mp hf1).2
          exact ⟨w, fun _ => ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hf_er).2).1,
            (Finset.mem_erase.mp hf_er).1, hfw, huw⟩⟩
        · rcases Finset.mem_union.mp hf23 with hf2 | hf3
          · have hfE := (Finset.mem_filter.mp hf2).1
            obtain ⟨w, hfw, huw⟩ := (Finset.mem_filter.mp hf2).2
            have hfD := (Finset.mem_filter.mp hfE).1
            have hfh : f ≠ h := fun heq => by
              subst heq
              exact efficientDom_block_indep (hg.trans' (by decide)) heff hhu hfw huw
            exact ⟨w, fun _ => ⟨hfD, hfh, hfw, huw⟩⟩
          · have hfE := (Finset.mem_filter.mp hf3).1
            obtain ⟨w, hfw, huw⟩ := (Finset.mem_filter.mp hf3).2
            have hfD := (Finset.mem_filter.mp hfE).1
            have hfh : f ≠ h := fun heq => by
              subst heq
              exact efficientDom_block_indep (hg.trans' (by decide)) heff hhu hfw huw
            exact ⟨w, fun _ => ⟨hfD, hfh, hfw, huw⟩⟩
      · exact ⟨u, fun h' => (hf h').elim⟩
    choose wf hwf using hpick
    have hwf_inj : Set.InjOn wf Sunion := by
      intro f₁ hf₁ f₂ hf₂ heq
      by_contra hne
      exact efficientDom_closed_disjoint heff (hwf f₁ hf₁).1 (hwf f₂ hf₂).1 hne
        (Or.inr (hwf f₁ hf₁).2.2.1) (Or.inr (hwf f₂ hf₂).2.2.1) heq
    have hwf_sub : Sunion.image wf ⊆ (G.neighborFinset u).erase h := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G _ _).mpr (hwf f hf).2.2.2⟩
      exact efficientDom_closed_disjoint heff (hwf f hf).1 hhD (hwf f hf).2.1 (Or.inr (hwf f hf).2.2.1) (Or.inl rfl)
    have hle := Finset.card_le_card hwf_sub
    rw [Finset.card_image_of_injOn hwf_inj, hScard,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hhu.symm),
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    dsimp only [S1, S2, S3] at hle
    have := hdeg_lo u
    omega
  -- For z₁: e₂ ∈ S1(z₁), so 1 + 1 + |Hits b z₁| + |Hits c z₁| ≤ deg(z₁) = 4 -> |Hits b z₁| + |Hits c z₁| ≤ 2!
  have hz₁_sum : (Hits b z₁).card + (Hits c z₁).card ≤ 2 := by
    have h1 := hdeg_split he₁D he₁d he₁z₁ (fun t ht hat => by
      have htx : t = x₁ := (efficientDom_block_at_most_one_edge hg heff hdD he₁D he₁d.symm hda hda ht he₁x₁ hat hax₁).2
      exact htx ▸ hz₁x₁.symm)
    have he2_in : e₂ ∈ ((Eblk a).erase e₁).filter (fun f => ∃ w, G.Adj f w ∧ G.Adj z₁ w) :=
      Finset.mem_filter.mpr ⟨he₂mem, u₂, he₂u₂, hz₁u₂⟩
    have hpos : 1 ≤ (((Eblk a).erase e₁).filter (fun f => ∃ w, G.Adj f w ∧ G.Adj z₁ w)).card :=
      Finset.card_pos.mpr ⟨e₂, he2_in⟩
    have h4 := hdeg_hi z₁
    omega
  -- For v₂: since deg(v₂) ≤ 4 < 5, empty_Az_forces_deg_ge_5 gives |S1(v₂)| ≥ 1, so |Hits b v₂| + |Hits c v₂| ≤ 2!
  have hv₂_sum : (Hits b v₂).card + (Hits c v₂).card ≤ 2 := by
    have h1 := hdeg_split he₂D he₂d he₂v₂ (fun t ht hat => by
      have htt2 : t = t₂ := (efficientDom_block_at_most_one_edge hg heff hdD he₂D he₂d.symm hda hda ht he₂t₂ hat hat₂).2
      exact htt2 ▸ hv₂t₂.symm)
    have hne : ¬(∀ h ∈ D, h ≠ d → h ≠ e₂ → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj v₂ u) := by
      intro hemp
      have h5 := empty_Az_forces_deg_ge_5 hg hdeg_lo hwvc heff hdD he₂D he₂d.symm hda he₂t₂ hat₂ he₂v₂ hv₂t₂ hemp
      have h4 := hdeg_hi v₂; omega
    push Not at hne
    obtain ⟨h, hhD, hhd, hhe₂, ht, w, hhw, hv₂w⟩ := hne
    have hpos : 1 ≤ (((Eblk a).erase e₂).filter (fun f => ∃ w, G.Adj f w ∧ G.Adj v₂ w)).card :=
      Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hhe₂, Finset.mem_filter.mpr ⟨hhD, hhd, ht⟩⟩, w, hhw, hv₂w⟩⟩
    have h4 := hdeg_hi v₂
    omega
  have ⟨hb0, hb1⟩ := hsym_bound b hdb hab.symm
  have ⟨hc0, hc1⟩ := hsym_bound c hdc hac.symm
  by_cases hbz : (Hits b z₁).card = 0
  · have := hb0 hbz; omega
  · by_cases hcz : (Hits c z₁).card = 0
    · have := hc0 hcz; omega
    · have hbz1 : (Hits b z₁).card = 1 := by omega
      have hcz1 : (Hits c z₁).card = 1 := by omega
      have := hb1 hbz1
      have := hc1 hcz1
      omega

/-- **Proposition 4.8 (Corollary — No `r`-regular well-ve-covered graphs for `r ≥ 3` under efficient domination):**
    No finite nonempty `r`-regular well-ve-covered graph with `r ≥ 3` and `g(G) ≥ 7`
    admits an efficient dominating set. -/
theorem no_regular_girth_7_efficient_dom [DecidableRel G.Adj]
    [Nonempty V]
    {r : ℕ} (hr : 3 ≤ r)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hreg : G.IsRegularOfDegree r)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) : False := by
  by_cases hr4 : 4 ≤ r
  · exact no_delta_ge_4_girth_7_efficient_dom hg (fun v => by rw [hreg v]; exact hr4) hwvc heff
  · exact no_max_deg_le_4_girth_7_efficient_dom hg
      (fun v => by rw [hreg v]; omega) (fun v => by rw [hreg v]; omega) hwvc heff

end MaxDegFour

/-! ### Section 5: Complete Nonexistence of Efficient Dominating Sets at Girth `≥ 7` (`δ ≥ 3`)

We strengthen Lemma `empty_Az_forces_deg_ge_5` to count degree-3 blocks (`D_3`), combine it with
the exact Moore sum bound, AM–GM, and a fraction-free polynomial identity, and eliminate every
finite nonempty well-ve-covered graph with `δ(G) ≥ 3` and `g(G) ≥ 7` admitting an efficient
dominating set—unconditionally, with no upper bound on `Δ(G)` and no connectivity hypothesis.
-/

section NoEfficientDomGirthSeven

variable {G : SimpleGraph V}

/-- Strengthened degree-3 block forcing from empty `A_a^*(z)`:
    if `a ∈ C_d`, `x ∈ C_e` (`a ~ x`), and `z ∈ C_e \ {x}` hits NO degree-3 block in
    `(E_a \ {e}) ∩ D_3`, then `z` hits at least `2 * (deg(d) - 1)` distinct degree-3 blocks. -/
lemma empty_Aa_star_lower_bound [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d e a x z : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x)
    (hez : G.Adj e z) (hzx : z ≠ x)
    (hAz_empty : ∀ h ∈ D, G.degree h = 3 → h ≠ d → h ≠ e →
      (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z u) :
    2 * (G.degree d - 1) ≤
      (D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj z w)).card := by
  classical
  let ED3z : Finset V := D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj z w)
  let Bb (b : V) : Finset V :=
    D.filter (fun f => G.degree f = 3 ∧ f ≠ d ∧ f ≠ e ∧
      (∃ y, G.Adj f y ∧ G.Adj b y) ∧ (∃ w, G.Adj f w ∧ G.Adj z w))
  have hBb_ge2 : ∀ b ∈ (G.neighborFinset d).erase a, 2 ≤ (Bb b).card := by
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hdb : G.Adj d b := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb).2
    have hstep : ∀ {f y}, f ∈ D → G.degree f = 3 → f ≠ d → G.Adj f y → G.Adj b y → f ∉ Bb b →
        ∃ h ∈ Bb b, ∃ t u v, G.Adj h t ∧ G.Adj h u ∧ G.Adj h v ∧
          t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ G.Adj b t ∧ G.Adj z u := by
      intro f y hfD hdegf hfd hfy hby hfnot
      have ⟨hef, _⟩ :=
        outside_blocks_distinct_and_nonadj hg heff hdD heD hfD hde hfd.symm hda hdb hba.symm hex hax hfy hby
      have hz_no_f : ∀ v, G.Adj f v → ¬G.Adj z v := fun v hfv hzv =>
        hfnot (Finset.mem_filter.mpr ⟨hfD, hdegf, hfd, hef.symm, ⟨y, hfy, hby⟩, ⟨v, hfv, hzv⟩⟩)
      obtain ⟨w, hfw, hwy, hzw, hxw, hyz, hcov⟩ :=
        exists_valid_pair_for_z_unadj hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef
          hda hdb hba.symm hex hax hfy hby hez hzx hz_no_f
      obtain ⟨h, hhD, hhd, hhe, _, hdegh, t, u, v, hht, hhu, hhv, htu, htv, huv, hab_t, hzu, _⟩ :=
        three_center_exchange_g7 hg hdeg hwvc heff hdD heD hfD hde hfd.symm hef
          hda hdb hba.symm hex hax hfy hby hez hzx hfw hwy hzw hxw hyz hcov
      have hbt : G.Adj b t := hab_t.resolve_left fun hat =>
        hAz_empty h hhD hdegh hhd hhe ⟨t, hht, hat⟩ u hhu hzu
      exact ⟨h, Finset.mem_filter.mpr ⟨hhD, hdegh, hhd, hhe, ⟨t, hht, hbt⟩, ⟨u, hhu, hzu⟩⟩,
        t, u, v, hht, hhu, hhv, htu, htv, huv, hbt, hzu⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨f₁, hf₁D, f₂, hf₂D, hf₁d, hf₂d, hf12, hdeg1, hdeg2, ⟨y₁, hf₁y₁, hby₁⟩, ⟨y₂, hf₂y₂, hby₂⟩⟩ :=
      deg_three_density_g7 hg hdeg hwvc heff hdD hdb
    obtain ⟨f_out, hf_outD, hdeg_out, hf_outd, y_out, hf_outy, hby_out, hf_out_not⟩ :
        ∃ f ∈ D, G.degree f = 3 ∧ f ≠ d ∧ ∃ y, G.Adj f y ∧ G.Adj b y ∧ f ∉ Bb b := by
      by_cases h1 : f₁ ∈ Bb b
      · have h2 : f₂ ∉ Bb b := fun h2 => by
          have : 2 ≤ (Bb b).card := Finset.one_lt_card.mpr ⟨f₁, h1, f₂, h2, hf12⟩
          omega
        exact ⟨f₂, hf₂D, hdeg2, hf₂d, y₂, hf₂y₂, hby₂, h2⟩
      · exact ⟨f₁, hf₁D, hdeg1, hf₁d, y₁, hf₁y₁, hby₁, h1⟩
    obtain ⟨f₀, hf₀Bb, t₀, u₀, v₀, hf₀t₀, hf₀u₀, hf₀v₀, htu₀, htv₀, huv₀, hbt₀, hzu₀⟩ :=
      hstep hf_outD hdeg_out hf_outd hf_outy hby_out hf_out_not
    have hf₀D := (Finset.mem_filter.mp hf₀Bb).1
    have hf₀d := (Finset.mem_filter.mp hf₀Bb).2.2.1
    have hf₀e := (Finset.mem_filter.mp hf₀Bb).2.2.2.1
    have huniq_f0 : ∀ u v, G.Adj e u → G.Adj f₀ v → G.Adj u v → u = z ∧ v = u₀ :=
      fun u v heu hfv huv => efficientDom_block_at_most_one_edge hg heff heD hf₀D hf₀e.symm heu hez hfv hf₀u₀ huv hzu₀
    obtain ⟨h', hh'D, hh'd, hh'e, hh'f0, hdegh', t', u', _, hh't', hh'u', _, _, _, _, hab_t', hzu', _⟩ :=
      three_center_exchange_g7 hg hdeg hwvc heff hdD heD hf₀D hde hf₀d.symm hf₀e.symm
        hda hdb hba.symm hex hax hf₀t₀ hbt₀ hez hzx hf₀v₀ htv₀.symm
        (fun h => huv₀ (huniq_f0 z v₀ hez hf₀v₀ h).2.symm)
        (fun h => hzx (huniq_f0 x v₀ hex hf₀v₀ h).1.symm)
        (fun h => htu₀ (huniq_f0 z t₀ hez hf₀t₀ h.symm).2)
        (fun u v heu hfv huv => Or.inr (Or.inl (huniq_f0 u v heu hfv huv).1))
    have hbt' : G.Adj b t' := hab_t'.resolve_left fun hat' =>
      hAz_empty h' hh'D hdegh' hh'd hh'e ⟨t', hh't', hat'⟩ u' hh'u' hzu'
    have hh'Bb : h' ∈ Bb b :=
      Finset.mem_filter.mpr ⟨hh'D, hdegh', hh'd, hh'e, ⟨t', hh't', hbt'⟩, ⟨u', hh'u', hzu'⟩⟩
    have h2 : 2 ≤ (Bb b).card := Finset.one_lt_card.mpr ⟨f₀, hf₀Bb, h', hh'Bb, hh'f0.symm⟩
    omega
  let Bunion : Finset V := ((G.neighborFinset d).erase a).biUnion Bb
  have hpw_Bb : Set.PairwiseDisjoint (↑((G.neighborFinset d).erase a) : Set V) Bb := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hdb₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb₁).2
    have hdb₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hb₂).2
    have hfD := (Finset.mem_filter.mp hf₁).1
    have hfd := (Finset.mem_filter.mp hf₁).2.2.1
    obtain ⟨y₁, hfy₁, hb₁y₁⟩ := (Finset.mem_filter.mp hf₁).2.2.2.2.1
    obtain ⟨y₂, hfy₂, hb₂y₂⟩ := (Finset.mem_filter.mp hf₂).2.2.2.2.1
    exact hne (efficientDom_block_at_most_one_edge hg heff hdD hfD hfd.symm hdb₁ hdb₂ hfy₁ hfy₂ hb₁y₁ hb₂y₂).1
  have hBunion_sub : Bunion ⊆ ED3z := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨_, _, hfBb⟩
    have hp := Finset.mem_filter.mp hfBb
    exact Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2.2.2.2⟩
  have hCd_rem : ((G.neighborFinset d).erase a).card = G.degree d - 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hda),
      SimpleGraph.card_neighborFinset_eq_degree]
  calc 2 * (G.degree d - 1)
      = 2 * ((G.neighborFinset d).erase a).card := by rw [hCd_rem]
    _ = ∑ _b ∈ (G.neighborFinset d).erase a, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ ∑ b ∈ (G.neighborFinset d).erase a, (Bb b).card := Finset.sum_le_sum hBb_ge2
    _ = Bunion.card := (Finset.card_biUnion hpw_Bb).symm
    _ ≤ ED3z.card := Finset.card_le_card hBunion_sub

/-- Every block vertex `u ∈ C_d` hits at least 2 distinct degree-3 blocks. -/
lemma card_ED3_ge_two [DecidableRel G.Adj]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d u : V} (hdD : d ∈ D) (hdu : G.Adj d u) :
    2 ≤ (D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)).card := by
  obtain ⟨h₁, hh₁D, h₂, hh₂D, _, _, h12, hd1, hd2, ht1, ht2⟩ :=
    deg_three_density_g7 hg hdeg hwvc heff hdD hdu
  exact Finset.one_lt_card.mpr ⟨h₁, Finset.mem_filter.mpr ⟨hh₁D, hd1, ht1⟩,
    h₂, Finset.mem_filter.mpr ⟨hh₂D, hd2, ht2⟩, h12⟩

/-- Across any block `C_d`, the sets of hit degree-3 blocks partition `D_3 \ {d}`. -/
lemma sum_ED3_block_g7 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d : V} (hdD : d ∈ D) :
    ∑ u ∈ G.neighborFinset d,
        (D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)).card =
      ((D.filter (fun h => G.degree h = 3)).erase d).card := by
  classical
  let ED3 (u : V) : Finset V := D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)
  have hpw : Set.PairwiseDisjoint (↑(G.neighborFinset d) : Set V) ED3 := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro h hh₁ hh₂
    have hdu₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₁
    have hdu₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hu₂
    have hhD := (Finset.mem_filter.mp hh₁).1
    obtain ⟨w₁, hhw₁, hu₁w₁⟩ := (Finset.mem_filter.mp hh₁).2.2
    obtain ⟨w₂, hhw₂, hu₂w₂⟩ := (Finset.mem_filter.mp hh₂).2.2
    have hhd : h ≠ d := fun heq => by
      subst heq
      exact efficientDom_block_indep (hg.trans' (by decide)) heff hdu₁ hhw₁ hu₁w₁
    exact hne (efficientDom_block_at_most_one_edge hg heff hdD hhD hhd.symm hdu₁ hdu₂ hhw₁ hhw₂ hu₁w₁ hu₂w₂).1
  have hunion : (G.neighborFinset d).biUnion ED3 = (D.filter (fun h => G.degree h = 3)).erase d := by
    ext h
    simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
      Finset.mem_filter, ED3]
    constructor
    · rintro ⟨u, hdu, hhD, hdegh, w, hhw, huw⟩
      have hhd : h ≠ d := fun heq => by
        subst heq
        exact efficientDom_block_indep (hg.trans' (by decide)) heff hdu hhw huw
      exact ⟨hhd, hhD, hdegh⟩
    · rintro ⟨hhd, hhD, hdegh⟩
      obtain ⟨u, w, hdu, hhw, huw⟩ := quotient_complete_g7 hconn hg hdeg hwvc heff d hdD h hhD hhd.symm
      exact ⟨u, hdu, hhD, hdegh, w, hhw, huw⟩
  rw [← Finset.card_biUnion hpw, hunion]

/-- Partition cardinality by a predicate on a `Finset`. -/
lemma finset_card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

/-- Lower bound `|D_3| ≥ 7` and upper bound `2 * deg(d) ≤ |D_3|` for every `d ∈ D \ D_3`. -/
lemma D3_card_bounds_g7 [DecidableRel G.Adj]
    [Nonempty V]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) :
    7 ≤ (D.filter (fun h => G.degree h = 3)).card ∧
    (∀ d ∈ D, G.degree d ≠ 3 → 2 * G.degree d ≤ (D.filter (fun h => G.degree h = 3)).card) := by
  classical
  let D3 : Finset V := D.filter (fun h => G.degree h = 3)
  let ED3 (u : V) : Finset V := D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)
  constructor
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨d₀, hd₀D, _, _⟩ := efficientDom_exists_center heff v₀
    obtain ⟨h₀, hh₀D, hdeg0⟩ := exists_deg_three_center_g7 hg hdeg hwvc heff ⟨d₀, hd₀D⟩
    have hsum := sum_ED3_block_g7 hconn hg hdeg hwvc heff hh₀D
    have hge : 6 ≤ ∑ u ∈ G.neighborFinset h₀, (ED3 u).card := by
      calc 6 = ∑ _u ∈ G.neighborFinset h₀, 2 := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hdeg0]
        _ ≤ ∑ u ∈ G.neighborFinset h₀, (ED3 u).card :=
            Finset.sum_le_sum fun u hu => card_ED3_ge_two hg hdeg hwvc heff hh₀D
              ((SimpleGraph.mem_neighborFinset G _ _).mp hu)
    have hh₀_in : h₀ ∈ D3 := Finset.mem_filter.mpr ⟨hh₀D, hdeg0⟩
    have her : (D3.erase h₀).card = D3.card - 1 := Finset.card_erase_of_mem hh₀_in
    dsimp only [D3, ED3] at *
    omega
  · intro d hdD hdegd
    have hsum := sum_ED3_block_g7 hconn hg hdeg hwvc heff hdD
    have hd_not : d ∉ D3 := fun h => hdegd (Finset.mem_filter.mp h).2
    have her : (D3.erase d).card = D3.card := by rw [Finset.erase_eq_of_notMem hd_not]
    have hge : 2 * G.degree d ≤ ∑ u ∈ G.neighborFinset d, (ED3 u).card := by
      calc 2 * G.degree d = ∑ _u ∈ G.neighborFinset d, 2 := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
        _ ≤ ∑ u ∈ G.neighborFinset d, (ED3 u).card :=
            Finset.sum_le_sum fun u hu => card_ED3_ge_two hg hdeg hwvc heff hdD
              ((SimpleGraph.mem_neighborFinset G _ _).mp hu)
    dsimp only [D3, ED3] at *
    omega

/-- **Lemma B:** If `D` contains any center of degree `≥ 4`, then `|D_3| ≥ 11`. -/
lemma deg4_center_forces_k_ge_11 [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    {d : V} (hdD : d ∈ D) (hdegd : G.degree d ≠ 3) :
    11 ≤ (D.filter (fun h => G.degree h = 3)).card := by
  classical
  let D3 : Finset V := D.filter (fun h => G.degree h = 3)
  let ED3 (u : V) : Finset V := D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)
  have hdegd4 : 4 ≤ G.degree d := by have := hdeg d; omega
  by_contra hlt
  push Not at hlt
  have hsum_d := sum_ED3_block_g7 hconn hg hdeg hwvc heff hdD
  have hd_not : d ∉ D3 := fun h => hdegd (Finset.mem_filter.mp h).2
  rw [Finset.erase_eq_of_notMem hd_not] at hsum_d
  -- By pigeonhole, some a ∈ C_d has |ED3 a| ≤ 2 (hence = 2), since 3 * deg(d) ≥ 12 > 10 ≥ |D_3|!
  have hex_a : ∃ a ∈ G.neighborFinset d, (ED3 a).card ≤ 2 := by
    by_contra hall
    push Not at hall
    have hge : 3 * G.degree d ≤ ∑ u ∈ G.neighborFinset d, (ED3 u).card := by
      calc 3 * G.degree d = ∑ _u ∈ G.neighborFinset d, 3 := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
        _ ≤ ∑ u ∈ G.neighborFinset d, (ED3 u).card := Finset.sum_le_sum fun u hu => hall u hu
    dsimp only [D3, ED3] at *
    omega
  obtain ⟨a, ha_mem, ha_le2⟩ := hex_a
  have hda : G.Adj d a := (SimpleGraph.mem_neighborFinset G _ _).mp ha_mem
  have ha_ge2 : 2 ≤ (ED3 a).card := card_ED3_ge_two hg hdeg hwvc heff hdD hda
  have ha_eq2 : (ED3 a).card = 2 := by omega
  obtain ⟨e, he_in⟩ := Finset.card_pos.mp (by omega : 0 < (ED3 a).card)
  have heD : e ∈ D := (Finset.mem_filter.mp he_in).1
  have hdege : G.degree e = 3 := (Finset.mem_filter.mp he_in).2.1
  obtain ⟨x, hex, hax⟩ := (Finset.mem_filter.mp he_in).2.2
  have hde : d ≠ e := fun h => hdegd (h ▸ hdege)
  -- |(ED3 a).erase e| = 1, while |(N(e).erase x)| = 2, so some z ∈ C_e \ {x} has A_a^*(z) = ∅!
  have hZcard : ((G.neighborFinset e).erase x).card = 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
      SimpleGraph.card_neighborFinset_eq_degree, hdege]
  obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZcard
  have hz₁m : z₁ ∈ (G.neighborFinset e).erase x := by rw [hZeq]; simp
  have hz₂m : z₂ ∈ (G.neighborFinset e).erase x := by rw [hZeq]; simp
  have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp hz₁m).1
  have hez₁ : G.Adj e z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁m).2
  have hz₂x : z₂ ≠ x := (Finset.mem_erase.mp hz₂m).1
  have hez₂ : G.Adj e z₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂m).2
  have hrem1 : ((ED3 a).erase e).card = 1 := by rw [Finset.card_erase_of_mem he_in, ha_eq2]
  obtain ⟨e₂, he2_eq⟩ := Finset.card_eq_one.mp hrem1
  have hex_empty : ∃ z, G.Adj e z ∧ z ≠ x ∧
      (∀ h ∈ D, G.degree h = 3 → h ≠ d → h ≠ e → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z u) := by
    by_cases h1 : ∀ h ∈ D, G.degree h = 3 → h ≠ d → h ≠ e → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z₁ u
    · exact ⟨z₁, hez₁, hz₁x, h1⟩
    · refine ⟨z₂, hez₂, hz₂x, ?_⟩
      push Not at h1
      obtain ⟨h₁, hh₁D, hdegh1, _, hh₁e, ht1, u₁, hh₁u₁, hz₁u₁⟩ := h1
      have hh₁_eq : h₁ = e₂ := by
        have hm : h₁ ∈ (ED3 a).erase e := Finset.mem_erase.mpr ⟨hh₁e, Finset.mem_filter.mpr ⟨hh₁D, hdegh1, ht1⟩⟩
        rw [he2_eq, Finset.mem_singleton] at hm; exact hm
      subst h₁
      intro h hhD hdegh _ hhe ht u hhu hz₂u
      have hh_eq : h = e₂ := by
        have hm : h ∈ (ED3 a).erase e := Finset.mem_erase.mpr ⟨hhe, Finset.mem_filter.mpr ⟨hhD, hdegh, ht⟩⟩
        rw [he2_eq, Finset.mem_singleton] at hm; exact hm
      subst h
      exact hz12 (efficientDom_block_at_most_one_edge hg heff heD hhD hhe.symm hez₁ hez₂ hh₁u₁ hhu hz₁u₁ hz₂u).1
  obtain ⟨z₀, hez₀, hz₀x, hAz0⟩ := hex_empty
  have hz₀_ge6 : 6 ≤ (ED3 z₀).card := by
    have := empty_Aa_star_lower_bound hg hdeg hwvc heff hdD heD hde hda hex hax hez₀ hz₀x hAz0
    dsimp only [ED3] at *; omega
  -- Sum |ED3 u| over the 3 vertices of C_e: ≥ 6 + 2 + 2 = 10, yet equals |D_3| - 1!
  have hsum_e := sum_ED3_block_g7 hconn hg hdeg hwvc heff heD
  have he_in_D3 : e ∈ D3 := Finset.mem_filter.mpr ⟨heD, hdege⟩
  have her_e : (D3.erase e).card = D3.card - 1 := Finset.card_erase_of_mem he_in_D3
  have hz₀_in : z₀ ∈ G.neighborFinset e := (SimpleGraph.mem_neighborFinset G _ _).mpr hez₀
  have hsum_split : ∑ u ∈ G.neighborFinset e, (ED3 u).card =
      (ED3 z₀).card + ∑ u ∈ (G.neighborFinset e).erase z₀, (ED3 u).card :=
    (Finset.add_sum_erase (G.neighborFinset e) (fun u => (ED3 u).card) hz₀_in).symm
  have hrem_ge4 : 4 ≤ ∑ u ∈ (G.neighborFinset e).erase z₀, (ED3 u).card := by
    calc 4 = ∑ _u ∈ (G.neighborFinset e).erase z₀, 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hz₀_in,
            SimpleGraph.card_neighborFinset_eq_degree, hdege]
      _ ≤ ∑ u ∈ (G.neighborFinset e).erase z₀, (ED3 u).card :=
          Finset.sum_le_sum fun u hu => card_ED3_ge_two hg hdeg hwvc heff heD
            ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu).2)
  dsimp only [D3, ED3] at *
  omega

/-- **Lemma 4.10:** No `4`-regular triangle-free induced subgraph on `9` vertices exists
    (for any triangle-free simple graph `G`). -/
lemma no_triangle_free_4_regular_9 [DecidableRel G.Adj]
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    {S : Finset V} (hScard : S.card = 9)
    (hreg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card = 4) : False := by
  classical
  obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let I : Finset V := G.neighborFinset v₀ ∩ S
  let R : Finset V := S \ insert v₀ I
  have hIcard : I.card = 4 := hreg v₀ hv₀S
  have hv₀_not_I : v₀ ∉ I := fun h => G.loopless.irrefl v₀ ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h).1)
  have hins_sub : insert v₀ I ⊆ S := Finset.insert_subset_iff.mpr ⟨hv₀S, Finset.inter_subset_right⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hins_sub, Finset.card_insert_of_notMem hv₀_not_I, hScard, hIcard]
  have hIsub : I ⊆ S := Finset.inter_subset_right
  have hRsub : R ⊆ S := Finset.sdiff_subset
  -- Every u ∈ I has 3 neighbors in R (since I is independent by triangle-freeness, and u ~ v₀)
  have hu_R : ∀ u ∈ I, (G.neighborFinset u ∩ R).card = 3 := by
    intro u huI
    have hv₀u : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp huI).1
    have huS : u ∈ S := (Finset.mem_inter.mp huI).2
    have hsplit : G.neighborFinset u ∩ S = insert v₀ (G.neighborFinset u ∩ R) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset, R, Finset.mem_sdiff]
      constructor
      · rintro ⟨huw, hwS⟩
        by_cases hwv : w = v₀
        · exact Or.inl hwv
        · right
          refine ⟨huw, hwS, ?_⟩
          intro hwi
          rcases hwi with rfl | hwI
          · exact hwv rfl
          · exact htri v₀ u w hv₀u huw ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hwI).1)
      · rintro (rfl | ⟨huw, hwS, _⟩)
        · exact ⟨hv₀u.symm, hv₀S⟩
        · exact ⟨huw, hwS⟩
    have hv₀_not : v₀ ∉ G.neighborFinset u ∩ R := fun h => by
      have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
      exact this (Finset.mem_insert_self v₀ I)
    have h4 := hreg u huS
    rw [hsplit, Finset.card_insert_of_notMem hv₀_not] at h4
    omega
  -- Double count edges between I and R: ∑_{r ∈ R} |N(r) ∩ I| = ∑_{u ∈ I} |N(u) ∩ R| = 12
  have hIR_sum : ∑ r ∈ R, (G.neighborFinset r ∩ I).card = 12 := by
    have hswap : ∑ r ∈ R, (G.neighborFinset r ∩ I).card = ∑ u ∈ I, (G.neighborFinset u ∩ R).card := by
      have h1 : ∀ r ∈ R, (G.neighborFinset r ∩ I).card = ∑ u ∈ I, if G.Adj r u then 1 else 0 := fun r _ => by
        rw [← Finset.card_filter]; congr 1; ext u
        simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]; tauto
      have h2 : ∀ u ∈ I, (G.neighborFinset u ∩ R).card = ∑ r ∈ R, if G.Adj r u then 1 else 0 := fun u _ => by
        rw [← Finset.card_filter]; congr 1; ext r
        simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    rw [hswap, Finset.sum_congr rfl hu_R, Finset.sum_const, smul_eq_mul, hIcard]
  -- Every r ∈ R has (N(r) ∩ I) ⊔ (N(r) ∩ R) = N(r) ∩ S (since r is not adjacent to v₀)
  have hr_split : ∀ r ∈ R, (G.neighborFinset r ∩ I).card + (G.neighborFinset r ∩ R).card = 4 := by
    intro r hrR
    have hrS : r ∈ S := hRsub hrR
    have hr_not_ins : r ∉ insert v₀ I := (Finset.mem_sdiff.mp hrR).2
    have hrv₀ : ¬G.Adj r v₀ := fun h => hr_not_ins (Finset.mem_insert_of_mem
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h.symm, hrS⟩))
    have hdisj : Disjoint (G.neighborFinset r ∩ I) (G.neighborFinset r ∩ R) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hw1).2)
    have hunion : (G.neighborFinset r ∩ I) ∪ (G.neighborFinset r ∩ R) = G.neighborFinset r ∩ S := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, R, Finset.mem_sdiff]
      constructor
      · rintro (⟨hrw, hwI⟩ | ⟨hrw, hwS, _⟩)
        · exact ⟨hrw, hIsub hwI⟩
        · exact ⟨hrw, hwS⟩
      · rintro ⟨hrw, hwS⟩
        by_cases hwI : w ∈ I
        · exact Or.inl ⟨hrw, hwI⟩
        · right
          refine ⟨hrw, hwS, fun hwi => ?_⟩
          rcases Finset.mem_insert.mp hwi with rfl | h'
          · exact hrv₀ hrw
          · exact hwI h'
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hreg r hrS]
  -- Hence ∑_{r ∈ R} |N(r) ∩ R| = 16 - 12 = 4, so there is an edge r₁ ~ r₂ inside R!
  have hRR_sum : ∑ r ∈ R, (G.neighborFinset r ∩ R).card = 4 := by
    have htot : ∑ r ∈ R, ((G.neighborFinset r ∩ I).card + (G.neighborFinset r ∩ R).card) = 16 := by
      rw [Finset.sum_congr rfl hr_split, Finset.sum_const, smul_eq_mul, hRcard]
    rw [Finset.sum_add_distrib, hIR_sum] at htot
    omega
  have hex_r1 : ∃ r₁ ∈ R, 0 < (G.neighborFinset r₁ ∩ R).card := by
    by_contra h0
    push Not at h0
    have : ∑ r ∈ R, (G.neighborFinset r ∩ R).card = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (h0 r hr)
    omega
  obtain ⟨r₁, hr₁R, hr₁pos⟩ := hex_r1
  obtain ⟨r₂, hr₂mem⟩ := Finset.card_pos.mp hr₁pos
  have hr₁r₂ : G.Adj r₁ r₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hr₂mem).1
  have hr₂R : r₂ ∈ R := (Finset.mem_inter.mp hr₂mem).2
  have hne12 : r₁ ≠ r₂ := G.ne_of_adj hr₁r₂
  -- Show |N(r₁) ∩ R| + |N(r₂) ∩ R| ≤ 3!
  have hsum12_le3 : (G.neighborFinset r₁ ∩ R).card + (G.neighborFinset r₂ ∩ R).card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have hsplit_R : ∑ r ∈ R, (G.neighborFinset r ∩ R).card =
        (G.neighborFinset r₁ ∩ R).card + (G.neighborFinset r₂ ∩ R).card +
        ∑ r ∈ (R.erase r₁).erase r₂, (G.neighborFinset r ∩ R).card := by
      have h1 := (Finset.add_sum_erase R (fun r => (G.neighborFinset r ∩ R).card) hr₁R).symm
      have hr₂_in : r₂ ∈ R.erase r₁ := Finset.mem_erase.mpr ⟨hne12.symm, hr₂R⟩
      have h2 := (Finset.add_sum_erase (R.erase r₁) (fun r => (G.neighborFinset r ∩ R).card) hr₂_in).symm
      omega
    have hrem0 : ∑ r ∈ (R.erase r₁).erase r₂, (G.neighborFinset r ∩ R).card = 0 := by omega
    have hall0 : ∀ r ∈ (R.erase r₁).erase r₂, (G.neighborFinset r ∩ R).card = 0 :=
      fun r hr => (Finset.sum_eq_zero_iff.mp hrem0) r hr
    have hsub1 : G.neighborFinset r₁ ∩ R ⊆ {r₂} := by
      intro w hw
      have hr₁w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1
      have hwR := (Finset.mem_inter.mp hw).2
      rw [Finset.mem_singleton]
      by_contra hwr2
      have hwr1 : w ≠ r₁ := (G.ne_of_adj hr₁w).symm
      have hw_rem : w ∈ (R.erase r₁).erase r₂ := Finset.mem_erase.mpr ⟨hwr2, Finset.mem_erase.mpr ⟨hwr1, hwR⟩⟩
      have hpos : 0 < (G.neighborFinset w ∩ R).card := Finset.card_pos.mpr
        ⟨r₁, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hr₁w.symm, hr₁R⟩⟩
      have := hall0 w hw_rem; omega
    have hsub2 : G.neighborFinset r₂ ∩ R ⊆ {r₁} := by
      intro w hw
      have hr₂w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1
      have hwR := (Finset.mem_inter.mp hw).2
      rw [Finset.mem_singleton]
      by_contra hwr1
      have hwr2 : w ≠ r₂ := (G.ne_of_adj hr₂w).symm
      have hw_rem : w ∈ (R.erase r₁).erase r₂ := Finset.mem_erase.mpr ⟨hwr2, Finset.mem_erase.mpr ⟨hwr1, hwR⟩⟩
      have hpos : 0 < (G.neighborFinset w ∩ R).card := Finset.card_pos.mpr
        ⟨r₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hr₂w.symm, hr₂R⟩⟩
      have := hall0 w hw_rem; omega
    have c1 : (G.neighborFinset r₁ ∩ R).card ≤ 1 := Finset.card_le_card hsub1
    have c2 : (G.neighborFinset r₂ ∩ R).card ≤ 1 := Finset.card_le_card hsub2
    omega
  -- Hence |N(r₁) ∩ I| + |N(r₂) ∩ I| ≥ 5 > 4 = |I|, forcing a common neighbor u ∈ I (triangle!)
  have h1 := hr_split r₁ hr₁R
  have h2 := hr_split r₂ hr₂R
  have hdisj_I : Disjoint (G.neighborFinset r₁ ∩ I) (G.neighborFinset r₂ ∩ I) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact htri r₁ r₂ u hr₁r₂
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu2).1)
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu1).1)
  have hle_I : ((G.neighborFinset r₁ ∩ I) ∪ (G.neighborFinset r₂ ∩ I)).card ≤ I.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hdisj_I, hIcard] at hle_I
  omega

/-- **Case `t = 0` (`D_3 = D`):** All centers in `D` have degree `3` is impossible. -/
lemma case_t_eq_zero_g7 [DecidableRel G.Adj]
    [Nonempty V]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    (hall3 : ∀ d ∈ D, G.degree d = 3) : False := by
  classical
  obtain ⟨hWpart, hDpw, hW_sum_deg, hblock_sum, hsum_sq⟩ := moore_block_identities_g7 hconn hg hdeg hwvc heff
  let W : Finset V := Finset.univ \ D
  have hD3_eq : D.filter (fun h => G.degree h = 3) = D :=
    Finset.filter_true_of_mem hall3
  have hN_ge7 : 7 ≤ D.card := by
    have := (D3_card_bounds_g7 hconn hg hdeg hwvc heff).1
    rwa [hD3_eq] at this
  have hWcard : W.card = 3 * D.card := by
    dsimp only [W]
    rw [hW_sum_deg, Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul]; ring
  have hN_le10 : D.card ≤ 10 := by
    have hmcs := moore_cauchy_schwarz_g7 hconn hg hdeg hwvc heff
    have hW_eq : Fintype.card V - D.card = W.card := by
      dsimp only [W]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
    rw [hW_eq, hWcard] at hmcs
    have hmul : D.card * D.card * (D.card - 1) ≤ D.card * D.card * 9 := by
      have : 3 * D.card * (3 * D.card) = D.card * D.card * 9 := by ring
      omega
    have hpos : 0 < D.card * D.card := by positivity
    have hle9 := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  -- Helper: if N ≤ 8, then Δ(G) ≤ 4, contradicting no_max_deg_le_4_girth_7_efficient_dom!
  have hN_ne_78 : ¬(D.card ≤ 8) := by
    intro hle8
    refine no_max_deg_le_4_girth_7_efficient_dom hg hdeg ?_ hwvc heff
    intro v
    by_cases hvD : v ∈ D
    · have := hall3 v hvD; omega
    · obtain ⟨d, hdD, hdv_or, _⟩ := efficientDom_exists_center heff v
      have hdv : G.Adj d v := hdv_or.resolve_left (fun h => hvD (h ▸ hdD))
      have hdv_mem : v ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G _ _).mpr hdv
      have hsum := hblock_sum d hdD
      have hsplit : ∑ u ∈ G.neighborFinset d, (G.degree u - 1) =
          (G.degree v - 1) + ∑ u ∈ (G.neighborFinset d).erase v, (G.degree u - 1) :=
        (Finset.add_sum_erase (G.neighborFinset d) (fun u => G.degree u - 1) hdv_mem).symm
      have hrem : 4 ≤ ∑ u ∈ (G.neighborFinset d).erase v, (G.degree u - 1) := by
        calc 4 = ∑ _u ∈ (G.neighborFinset d).erase v, 2 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hdv_mem,
                SimpleGraph.card_neighborFinset_eq_degree, hall3 d hdD]
          _ ≤ ∑ u ∈ (G.neighborFinset d).erase v, (G.degree u - 1) :=
              Finset.sum_le_sum fun u _ => by have := hdeg u; omega
      omega
  -- Helper: if N = 10, exact Moore sum fails because some vertex has degree ≥ 5!
  have hN_ne_10 : D.card ≠ 10 := by
    intro hN10
    have hex5 : ∃ v : V, 5 ≤ G.degree v := by
      by_contra hall4
      push Not at hall4
      exact no_max_deg_le_4_girth_7_efficient_dom hg hdeg (fun v => by have := hall4 v; omega) hwvc heff
    obtain ⟨v₀, hv₀5⟩ := hex5
    have hv₀D : v₀ ∉ D := fun h => by have := hall3 v₀ h; omega
    obtain ⟨d₀, hd₀D, hdv₀_or, _⟩ := efficientDom_exists_center heff v₀
    have hdv₀ : G.Adj d₀ v₀ := hdv₀_or.resolve_left (fun h => hv₀D (h ▸ hd₀D))
    -- Every block d ∈ D has Q_d ≥ 27, and d₀ has Q_{d₀} ≥ 28!
    have hQd_ge27 : ∀ d ∈ D, 27 ≤ ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := by
      intro d hdD
      have hcs := finset_sq_sum_le_card_mul_sum_sq (G.neighborFinset d) (fun u => G.degree u - 1)
      rw [hblock_sum d hdD, SimpleGraph.card_neighborFinset_eq_degree, hall3 d hdD, hN10] at hcs
      omega
    have hQd0_ge28 : 28 ≤ ∑ u ∈ G.neighborFinset d₀, (G.degree u - 1) ^ 2 := by
      have hrem2 : ((G.neighborFinset d₀).erase v₀).card = 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hdv₀),
          SimpleGraph.card_neighborFinset_eq_degree, hall3 d₀ hd₀D]
      obtain ⟨u₁, u₂, hu12, hreq⟩ := Finset.card_eq_two.mp hrem2
      have hv₀m : v₀ ∈ G.neighborFinset d₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hdv₀
      have hsum1 := (Finset.add_sum_erase (G.neighborFinset d₀) (fun u => G.degree u - 1) hv₀m).symm
      have hsum2 := (Finset.add_sum_erase (G.neighborFinset d₀) (fun u => (G.degree u - 1) ^ 2) hv₀m).symm
      rw [hreq, Finset.sum_pair hu12] at hsum1 hsum2
      rw [hblock_sum d₀ hd₀D, hN10] at hsum1
      set x0 : ℕ := G.degree v₀ - 1
      set x1 : ℕ := G.degree u₁ - 1
      set x2 : ℕ := G.degree u₂ - 1
      have hx0 : 4 ≤ x0 := by omega
      have hsum_z : (x0 : ℤ) + (x1 : ℤ) + (x2 : ℤ) = 9 := by omega
      have hsq_z : 28 ≤ (x0 : ℤ) ^ 2 + (x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((x1 : ℤ) - (x2 : ℤ)), sq_nonneg ((x0 : ℤ) - 4)]
      have hsq_n : 28 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by exact_mod_cast hsq_z
      omega
    have hsum_split : ∑ x ∈ W, (G.degree x - 1) ^ 2 =
        (∑ u ∈ G.neighborFinset d₀, (G.degree u - 1) ^ 2) +
        ∑ d ∈ D.erase d₀, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := by
      dsimp only [W]
      rw [← hWpart, Finset.sum_biUnion hDpw]
      exact (Finset.add_sum_erase D (fun d => ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2) hd₀D).symm
    have hrest : 9 * 27 ≤ ∑ d ∈ D.erase d₀, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := by
      calc 9 * 27 = ∑ _d ∈ D.erase d₀, 27 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hd₀D, hN10]
        _ ≤ ∑ d ∈ D.erase d₀, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 :=
            Finset.sum_le_sum fun d hd => hQd_ge27 d (Finset.mem_erase.mp hd).2
    dsimp only [W] at hWcard hsum_sq hsum_split
    rw [hWcard, hN10] at hsum_sq
    omega
  -- Therefore N = 9!
  have hN9 : D.card = 9 := by omega
  -- Key N=9 lemma: if a ∈ C_d has deg(a) = 3 and a ~ x ∈ C_e (d ≠ e), then deg(x) = 3 AND C_e has a vertex of degree 5!
  have hdeg3_edge : ∀ {d e a x}, d ∈ D → e ∈ D → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
      G.degree a = 3 → G.degree x = 3 ∧ ∃ z, G.Adj e z ∧ G.degree z = 5 := by
    intro d e a x hdD heD hde hda hex hax hdega
    -- Since deg(a) = 3, |E_a| = 2, so |(E_a \ {e})| = 1, while |C_e \ {x}| = 2 -> some z ∈ C_e \ {x} has A_a^*(z) = ∅!
    let Ea_rem : Finset V := D.filter (fun h => h ≠ d ∧ h ≠ e ∧ ∃ t, G.Adj h t ∧ G.Adj a t)
    have hEa_le1 : Ea_rem.card ≤ 1 := by
      have hpick : ∀ h : V, ∃ t : V, h ∈ Ea_rem → G.Adj h t ∧ G.Adj a t := by
        intro h
        by_cases hh : h ∈ Ea_rem
        · obtain ⟨t, hht, hat⟩ := (Finset.mem_filter.mp hh).2.2.2; exact ⟨t, fun _ => ⟨hht, hat⟩⟩
        · exact ⟨a, fun h' => (hh h').elim⟩
      choose tf htf using hpick
      have hinj : Set.InjOn tf Ea_rem := fun h₁ hh₁ h₂ hh₂ heq => by
        by_contra hne
        exact efficientDom_closed_disjoint heff (Finset.mem_filter.mp hh₁).1 (Finset.mem_filter.mp hh₂).1 hne
          (Or.inr (htf h₁ hh₁).1) (Or.inr (htf h₂ hh₂).1) heq
      have hsub : Ea_rem.image tf ⊆ ((G.neighborFinset a).erase d).erase x := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨h, hh, rfl⟩
        have hhD := (Finset.mem_filter.mp hh).1
        have hhd := (Finset.mem_filter.mp hh).2.1
        have hhe := (Finset.mem_filter.mp hh).2.2.1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset G _ _).mpr (htf h hh).2⟩⟩
        · exact efficientDom_closed_disjoint heff hhD heD hhe (Or.inr (htf h hh).1) (Or.inr hex)
        · exact efficientDom_closed_disjoint heff hhD hdD hhd (Or.inr (htf h hh).1) (Or.inl rfl)
      have hle := Finset.card_le_card hsub
      have hdm : d ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G _ _).mpr hda.symm
      have hxm : x ∈ (G.neighborFinset a).erase d := Finset.mem_erase.mpr
        ⟨efficientDom_closed_disjoint heff heD hdD hde.symm (Or.inr hex) (Or.inl rfl),
         (SimpleGraph.mem_neighborFinset G _ _).mpr hax⟩
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hxm, Finset.card_erase_of_mem hdm,
        SimpleGraph.card_neighborFinset_eq_degree, hdega] at hle
      exact hle
    have hZ2 : ((G.neighborFinset e).erase x).card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
        SimpleGraph.card_neighborFinset_eq_degree, hall3 e heD]
    obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2
    have hz₁m : z₁ ∈ (G.neighborFinset e).erase x := by rw [hZeq]; simp
    have hz₂m : z₂ ∈ (G.neighborFinset e).erase x := by rw [hZeq]; simp
    have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp hz₁m).1
    have hez₁ : G.Adj e z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₁m).2
    have hz₂x : z₂ ≠ x := (Finset.mem_erase.mp hz₂m).1
    have hez₂ : G.Adj e z₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz₂m).2
    have hex_z : ∃ z, G.Adj e z ∧ z ≠ x ∧ 5 ≤ G.degree z := by
      by_cases h1 : ∀ h ∈ D, h ≠ d → h ≠ e → (∃ t, G.Adj h t ∧ G.Adj a t) → ∀ u, G.Adj h u → ¬G.Adj z₁ u
      · exact ⟨z₁, hez₁, hz₁x, empty_Az_forces_deg_ge_5 hg hdeg hwvc heff hdD heD hde hda hex hax hez₁ hz₁x h1⟩
      · refine ⟨z₂, hez₂, hz₂x, empty_Az_forces_deg_ge_5 hg hdeg hwvc heff hdD heD hde hda hex hax hez₂ hz₂x ?_⟩
        push Not at h1
        obtain ⟨h₁, hh₁D, hh₁d, hh₁e, ht1, u₁, hh₁u₁, hz₁u₁⟩ := h1
        have hh₁m : h₁ ∈ Ea_rem := Finset.mem_filter.mpr ⟨hh₁D, hh₁d, hh₁e, ht1⟩
        intro h hhD hhd hhe ht u hhu hz₂u
        have hhm : h ∈ Ea_rem := Finset.mem_filter.mpr ⟨hhD, hhd, hhe, ht⟩
        have hh_eq : h = h₁ := by
          by_contra hne
          have := Finset.one_lt_card.mpr ⟨h₁, hh₁m, h, hhm, fun h' => hne h'.symm⟩
          omega
        subst hh_eq
        exact hz12 (efficientDom_block_at_most_one_edge hg heff heD hh₁D hh₁e.symm hez₁ hez₂ hh₁u₁ hhu hz₁u₁ hz₂u).1
    obtain ⟨z, hez, hzx, hdegz5⟩ := hex_z
    -- Now in C_e = {x, z, z'}, (deg(x)-1) + (deg(z)-1) + (deg(z')-1) = 8 with deg(z)-1 ≥ 4 and others ≥ 2!
    have hrem1 : (((G.neighborFinset e).erase x).erase z).card = 1 := by
      have hxm : x ∈ G.neighborFinset e := (SimpleGraph.mem_neighborFinset G _ _).mpr hex
      have hzm : z ∈ (G.neighborFinset e).erase x := Finset.mem_erase.mpr ⟨hzx, (SimpleGraph.mem_neighborFinset G _ _).mpr hez⟩
      rw [Finset.card_erase_of_mem hzm, Finset.card_erase_of_mem hxm,
        SimpleGraph.card_neighborFinset_eq_degree, hall3 e heD]
    obtain ⟨z', hz'eq⟩ := Finset.card_eq_one.mp hrem1
    have hxm : x ∈ G.neighborFinset e := (SimpleGraph.mem_neighborFinset G _ _).mpr hex
    have hzm : z ∈ (G.neighborFinset e).erase x := Finset.mem_erase.mpr ⟨hzx, (SimpleGraph.mem_neighborFinset G _ _).mpr hez⟩
    have hsum := hblock_sum e heD
    rw [hN9] at hsum
    have hs1 := (Finset.add_sum_erase (G.neighborFinset e) (fun u => G.degree u - 1) hxm).symm
    have hs2 := (Finset.add_sum_erase ((G.neighborFinset e).erase x) (fun u => G.degree u - 1) hzm).symm
    rw [hz'eq, Finset.sum_singleton] at hs2
    have := hdeg x; have := hdeg z'
    exact ⟨by omega, z, hez, by omega⟩
  -- Every block C_d (d ∈ D) has a UNIQUE vertex of degree 5 (and two vertices of degree 3)!
  have hblock_deg5 : ∀ d ∈ D, ∃ v ∈ G.neighborFinset d, G.degree v = 5 ∧
      ∀ u ∈ G.neighborFinset d, u ≠ v → G.degree u = 3 := by
    intro d hdD
    -- First, C_d has at least one vertex a of degree 3 (else sum (deg-1) ≥ 9 > 8)
    have hex3 : ∃ a ∈ G.neighborFinset d, G.degree a = 3 := by
      by_contra hall4
      push Not at hall4
      have hge : 9 ≤ ∑ u ∈ G.neighborFinset d, (G.degree u - 1) := by
        calc 9 = ∑ _u ∈ G.neighborFinset d, 3 := by
              rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hall3 d hdD]
          _ ≤ ∑ u ∈ G.neighborFinset d, (G.degree u - 1) :=
              Finset.sum_le_sum fun u hu => by have := hdeg u; have := hall4 u hu; omega
      have := hblock_sum d hdD; omega
    obtain ⟨a, ham, hdega⟩ := hex3
    have hda : G.Adj d a := (SimpleGraph.mem_neighborFinset G _ _).mp ham
    obtain ⟨e, heD, hed, x, hex, hax⟩ := exists_outside_block hg hdeg heff hdD hda
    have hdegx : G.degree x = 3 := (hdeg3_edge hdD heD hed.symm hda hex hax hdega).1
    obtain ⟨v, hdv, hdegv⟩ := (hdeg3_edge heD hdD hed hex hda hax.symm hdegx).2
    have hvm : v ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G _ _).mpr hdv
    refine ⟨v, hvm, hdegv, fun u hum huv => ?_⟩
    have hsum := hblock_sum d hdD
    rw [hN9] at hsum
    have hs1 := (Finset.add_sum_erase (G.neighborFinset d) (fun w => G.degree w - 1) hvm).symm
    have hum' : u ∈ (G.neighborFinset d).erase v := Finset.mem_erase.mpr ⟨huv, hum⟩
    have hs2 := (Finset.add_sum_erase ((G.neighborFinset d).erase v) (fun w => G.degree w - 1) hum').symm
    have hrem1 : (((G.neighborFinset d).erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hum', Finset.card_erase_of_mem hvm,
        SimpleGraph.card_neighborFinset_eq_degree, hall3 d hdD]
    obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hrem1
    rw [hweq, Finset.sum_singleton] at hs2
    have := hdeg u; have := hdeg w
    omega
  -- Let V5 = {v ∈ W : deg(v) = 5}; show |V5| = 9 and G[V5] is 4-regular (triangle-free -> contradiction!)
  let V5 : Finset V := W.filter (fun v => G.degree v = 5)
  have hV5_card : V5.card = 9 := by
    have h1 : V5 = D.biUnion (fun d => (G.neighborFinset d).filter (fun v => G.degree v = 5)) := by
      dsimp only [V5, W]
      rw [← hWpart, Finset.filter_biUnion]
    have hpw5 : Set.PairwiseDisjoint (↑D : Set V) (fun d => (G.neighborFinset d).filter (fun v => G.degree v = 5)) := by
      intro d₁ hd₁ d₂ hd₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hDpw hd₁ hd₂ hne)
    rw [h1, Finset.card_biUnion hpw5]
    have hfilt1 : ∀ d ∈ D, ((G.neighborFinset d).filter (fun v => G.degree v = 5)).card = 1 := by
      intro d hdD
      obtain ⟨v, hvm, hdegv, hrest⟩ := hblock_deg5 d hdD
      have heq : (G.neighborFinset d).filter (fun u => G.degree u = 5) = {v} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hum, hdegu⟩
          by_contra huv
          have := hrest u hum huv; omega
        · rintro rfl; exact ⟨hvm, hdegv⟩
      rw [heq, Finset.card_singleton]
    rw [Finset.sum_congr rfl hfilt1, Finset.sum_const, smul_eq_mul, mul_one, hN9]
  have hV5_reg : ∀ v ∈ V5, (G.neighborFinset v ∩ V5).card = 4 := by
    intro v hv5
    have hvW : v ∈ W := (Finset.mem_filter.mp hv5).1
    have hdegv : G.degree v = 5 := (Finset.mem_filter.mp hv5).2
    have hvD : v ∉ D := (Finset.mem_sdiff.mp hvW).2
    obtain ⟨d, hdD, hdv_or, huniq⟩ := efficientDom_exists_center heff v
    have hdv : G.Adj d v := hdv_or.resolve_left (fun h => hvD (h ▸ hdD))
    have heq : G.neighborFinset v ∩ V5 = (G.neighborFinset v).erase d := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, V5, Finset.mem_filter, W,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvu, huD, _⟩
        exact ⟨fun h => huD (h ▸ hdD), hvu⟩
      · rintro ⟨hud, hvu⟩
        have huD : u ∉ D := fun huD => hud (huniq u huD (Or.inr hvu.symm))
        refine ⟨hvu, huD, ?_⟩
        obtain ⟨e, heD, heu_or, _⟩ := efficientDom_exists_center heff u
        have heu : G.Adj e u := heu_or.resolve_left (fun h => huD (h ▸ heD))
        have hed : e ≠ d := fun h => efficientDom_block_indep (hg.trans' (by decide)) heff hdv (h ▸ heu) hvu
        obtain ⟨v_e, hv_e_m, hdeg_ve, hrest_e⟩ := hblock_deg5 e heD
        by_cases huv_e : u = v_e
        · exact huv_e ▸ hdeg_ve
        · exfalso
          have hdegu3 : G.degree u = 3 := hrest_e u ((SimpleGraph.mem_neighborFinset G _ _).mpr heu) huv_e
          have hdegv3 : G.degree v = 3 := (hdeg3_edge heD hdD hed heu hdv hvu.symm hdegu3).1
          omega
    rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hdv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdegv]
  exact no_triangle_free_4_regular_9
    (fun _ _ _ hab hbc hac => no_cycle3 (hg.trans' (by decide)) hab hbc hac.symm)
    hV5_card hV5_reg

/-- **Case `t = 1`:** Exactly one center in `D` has degree `≠ 3` is impossible. -/
lemma case_t_eq_one_g7 [DecidableRel G.Adj]
    [Nonempty V]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    (ht1 : (D.filter (fun d => G.degree d ≠ 3)).card = 1) : False := by
  classical
  let D3 : Finset V := D.filter (fun h => G.degree h = 3)
  let D4 : Finset V := D.filter (fun h => G.degree h ≠ 3)
  have ht1' : D4.card = 1 := ht1
  obtain ⟨d₀, hD4_eq⟩ := Finset.card_eq_one.mp ht1'
  have hd₀_in : d₀ ∈ D4 := by rw [hD4_eq]; simp
  have hd₀D : d₀ ∈ D := (Finset.mem_filter.mp hd₀_in).1
  have hdegd₀ : G.degree d₀ ≠ 3 := (Finset.mem_filter.mp hd₀_in).2
  have hk11 : 11 ≤ D3.card := deg4_center_forces_k_ge_11 hconn hg hdeg hwvc heff hd₀D hdegd₀
  have h2r : 2 * G.degree d₀ ≤ D3.card := (D3_card_bounds_g7 hconn hg hdeg hwvc heff).2 d₀ hd₀D hdegd₀
  obtain ⟨hWpart, hDpw, hW_sum_deg, hblock_sum, hsum_sq⟩ := moore_block_identities_g7 hconn hg hdeg hwvc heff
  let W : Finset V := Finset.univ \ D
  have hD_part : D3.card + D4.card = D.card := finset_card_filter_split D (fun h => G.degree h = 3)
  have hN_eq : D.card = D3.card + 1 := by omega
  have hD3_eq : D3 = D.erase d₀ := by
    ext x; simp only [D3, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxD, h3⟩; exact ⟨fun h => hdegd₀ (h ▸ h3), hxD⟩
    · rintro ⟨hxd, hxD⟩
      refine ⟨hxD, ?_⟩
      by_contra hne3
      have hx4 : x ∈ D4 := Finset.mem_filter.mpr ⟨hxD, hne3⟩
      rw [hD4_eq, Finset.mem_singleton] at hx4
      exact hxd hx4
  have hM_eq : W.card = 3 * D3.card + G.degree d₀ := by
    dsimp only [W]
    rw [hW_sum_deg, ← Finset.add_sum_erase D (fun d => G.degree d) hd₀D, ← hD3_eq]
    have hsum3 : ∑ d ∈ D3, G.degree d = 3 * D3.card := by
      rw [Finset.sum_congr rfl (fun d hd => (Finset.mem_filter.mp hd).2), Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Exact Moore on D3: 3 * (D.card - 1) * W.card ≥ D3.card * (D.card - 1)^2
  have hQd_ge : ∀ d ∈ D3, (D.card - 1) ^ 2 ≤ 3 * ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := by
    intro d hd3
    have hdD : d ∈ D := (Finset.mem_filter.mp hd3).1
    have hdeg3 : G.degree d = 3 := (Finset.mem_filter.mp hd3).2
    have hcs := finset_sq_sum_le_card_mul_sum_sq (G.neighborFinset d) (fun u => G.degree u - 1)
    rw [hblock_sum d hdD, SimpleGraph.card_neighborFinset_eq_degree, hdeg3] at hcs
    exact hcs
  have hsum_D3 : D3.card * (D.card - 1) ^ 2 ≤ 3 * ∑ x ∈ W, (G.degree x - 1) ^ 2 := by
    calc D3.card * (D.card - 1) ^ 2
        = ∑ _d ∈ D3, (D.card - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ D3, 3 * ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := Finset.sum_le_sum hQd_ge
      _ = 3 * ∑ d ∈ D3, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2 :=
          Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = 3 * ∑ x ∈ W, (G.degree x - 1) ^ 2 := by
          dsimp only [W]; rw [← hWpart, Finset.sum_biUnion hDpw]
  have hsq_ub : ∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ (D.card - 1) * W.card := by
    dsimp only [W] at hsum_sq ⊢
    have hN1 : 1 ≤ D.card := by omega
    have : D.card * W.card = W.card + (D.card - 1) * W.card := by
      calc D.card * W.card = (1 + (D.card - 1)) * W.card := by congr 1; omega
        _ = W.card + (D.card - 1) * W.card := by ring
    dsimp only [W] at this; omega
  have hcomb : D3.card * (D.card - 1) ^ 2 ≤ 3 * ((D.card - 1) * W.card) :=
    hsum_D3.trans (Nat.mul_le_mul_left 3 hsq_ub)
  have hNsub : D.card - 1 = D3.card := by omega
  rw [hNsub] at hcomb
  nlinarith

/-- Pure integer helper (Step B of `case_t_ge_two_g7`): eliminates `1/r` without division. -/
lemma cancel_r_inv_g7 {r k t N s q sumE : ℤ}
    (hr4 : 4 ≤ r) (h2rk : 2 * r ≤ k) (h2s : 2 * s ≤ k * t)
    (hpair : (2 * r - 2) * (s - r) ≤ (k + 2 * r - 4) * (t - 1) + (2 * r - 4) * sumE)
    (hamgm : 4 * sumE ≤ q)
    (hcs : (N - 1) ^ 2 ≤ r * q) :
    4 * (N - 1) ^ 2 * (s - r - t + 1) ≤ ((N - 1) ^ 2 + 4 * k * t - 8 * s) * q := by
  have hstep1 : 4 * (r - 1) * (s - r) ≤ 2 * (k + 2 * r - 4) * (t - 1) + (r - 2) * q := by
    have : 2 * (2 * r - 4) * sumE = (r - 2) * (4 * sumE) := by ring
    have hmul : (r - 2) * (4 * sumE) ≤ (r - 2) * q := mul_le_mul_of_nonneg_left hamgm (by linarith)
    linarith
  have hstep2 : 4 * (r - 2) * (s - r - t + 1) ≤ (r - 2) * q + (2 * k * t - 4 * s) := by
    have hrew : 4 * (r - 1) * (s - r) - 2 * (k + 2 * r - 4) * (t - 1) =
        4 * (r - 2) * (s - r - t + 1) + (2 * k - 4 * r) - (2 * k * t - 4 * s) := by ring
    linarith
  have hD_nn : 0 ≤ (2 * k * t - 4 * s) * (N - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg (N - 1))
  have hcancel : 0 ≤ (2 * (r - 2) - r) * ((2 * k * t - 4 * s) * (N - 1) ^ 2) :=
    mul_nonneg (by linarith) hD_nn
  have hmul1 : r * (N - 1) ^ 2 * (4 * (r - 2) * (s - r - t + 1)) ≤
      r * (N - 1) ^ 2 * ((r - 2) * q + (2 * k * t - 4 * s)) :=
    mul_le_mul_of_nonneg_left hstep2 (mul_nonneg (by linarith) (sq_nonneg (N - 1)))
  have hmul2 : 2 * (r - 2) * (2 * k * t - 4 * s) * (N - 1) ^ 2 ≤
      2 * (r - 2) * (2 * k * t - 4 * s) * (r * q) :=
    mul_le_mul_of_nonneg_left hcs (mul_nonneg (by linarith) (by linarith))
  have hprod : r * (r - 2) * (4 * (N - 1) ^ 2 * (s - r - t + 1)) ≤
      r * (r - 2) * (((N - 1) ^ 2 + 4 * k * t - 8 * s) * q) := by
    linarith
  have hr_pos : 0 < r * (r - 2) := mul_pos (by linarith) (by linarith)
  exact le_of_mul_le_mul_left hprod hr_pos

/-- Pure integer helper (Step C of `case_t_ge_two_g7`): exact Master Polynomial contradiction
    for all `k ≥ 11`, `t ≥ 2` up to infinity. -/
lemma master_poly_contradiction_g7 {k t s sumQ : ℤ}
    (hk : 11 ≤ k) (ht : 2 ≤ t) (h2s : 2 * s ≤ k * t) (hsumQ_nn : 0 ≤ sumQ)
    (hlb : 4 * (k + t - 1) ^ 2 * ((t - 1) * (s - t)) ≤
      ((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * sumQ)
    (hub : 3 * sumQ + k * (k + t - 1) ^ 2 ≤ 3 * ((k + t - 1) * (3 * k + s))) : False := by
  set Qbig : ℤ := 3 * s - k * (k + t - 10)
  have hNpos : 0 < k + t - 1 := by linarith
  have hQ_ub : 3 * sumQ ≤ (k + t - 1) * Qbig := by
    have heq : 3 * ((k + t - 1) * (3 * k + s)) - k * (k + t - 1) ^ 2 = (k + t - 1) * Qbig := by
      dsimp only [Qbig]; ring
    linarith
  have hQbig_nn : 0 ≤ Qbig := by
    have : 0 ≤ (k + t - 1) * Qbig := by linarith
    exact nonneg_of_mul_nonneg_right this hNpos
  have hP_pos : 0 ≤ (k + t - 1) ^ 2 + 4 * k * t - 8 * s := by
    have := sq_nonneg (k + t - 1); linarith
  have hmaster_mul : (k + t - 1) * (12 * (k + t - 1) * (t - 1) * (s - t)) ≤
      (k + t - 1) * (((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * Qbig) := by
    calc (k + t - 1) * (12 * (k + t - 1) * (t - 1) * (s - t))
        = 3 * (4 * (k + t - 1) ^ 2 * ((t - 1) * (s - t))) := by ring
      _ ≤ 3 * (((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * sumQ) := by linarith
      _ = ((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * (3 * sumQ) := by ring
      _ ≤ ((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * ((k + t - 1) * Qbig) :=
          mul_le_mul_of_nonneg_left hQ_ub hP_pos
      _ = (k + t - 1) * (((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * Qbig) := by ring
  have hmaster : 12 * (k + t - 1) * (t - 1) * (s - t) ≤
      ((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * Qbig :=
    le_of_mul_le_mul_left hmaster_mul hNpos
  have hident : 3 * (((k + t - 1) ^ 2 + 4 * k * t - 8 * s) * Qbig -
      12 * (k + t - 1) * (t - 1) * (s - t)) =
      -8 * Qbig ^ 2 + (-5 * k ^ 2 - 2 * k * t - 9 * t ^ 2 + 86 * k + 18 * t - 9) * Qbig -
      12 * (k + t - 1) * (t - 1) * (k * (k + t - 10) - 3 * t) := by
    dsimp only [Qbig]; ring
  have hge0 : 0 ≤ -8 * Qbig ^ 2 + (-5 * k ^ 2 - 2 * k * t - 9 * t ^ 2 + 86 * k + 18 * t - 9) * Qbig -
      12 * (k + t - 1) * (t - 1) * (k * (k + t - 10) - 3 * t) := by linarith
  have hconst_pos : 0 < 12 * (k + t - 1) * (t - 1) * (k * (k + t - 10) - 3 * t) := by
    have h2 : 0 < t - 1 := by linarith
    have h3 : 0 < k * (k + t - 10) - 3 * t := by nlinarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) hNpos) h2) h3
  by_cases ht6 : 6 ≤ t
  · have hcQ_neg : -5 * k ^ 2 - 2 * k * t - 9 * t ^ 2 + 86 * k + 18 * t - 9 < 0 := by
      have hrew : -5 * k ^ 2 - 2 * k * t - 9 * t ^ 2 + 86 * k + 18 * t - 9 =
          -(5 * (k - 11) ^ 2 + 2 * (k - 11) * (t - 6) + 9 * (t - 6) ^ 2 +
            36 * (k - 11) + 112 * (t - 6) + 16) := by ring
      rw [hrew]
      have h1 : 0 ≤ (k - 11) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (k - 11) * (t - 6) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ (t - 6) ^ 2 := sq_nonneg _
      linarith
    have hq_nonpos : (-5 * k ^ 2 - 2 * k * t - 9 * t ^ 2 + 86 * k + 18 * t - 9) * Qbig ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcQ_neg) hQbig_nn
    have hsq := sq_nonneg Qbig
    linarith
  · -- Remaining 6 finite pairs: t ∈ {2, 3, 4, 5}, and since 2k - 20 ≤ t ≤ 5, k ∈ {11, 12}!
    have h2Q_ub : 2 * Qbig ≤ k * (t - 2 * k + 20) := by dsimp only [Qbig]; linarith
    have hk_le12 : k ≤ 12 := by
      have : 0 ≤ k * (t - 2 * k + 20) := by linarith
      have : 0 ≤ t - 2 * k + 20 := nonneg_of_mul_nonneg_right this (by linarith)
      omega
    have ht_le5 : t ≤ 5 := by omega
    have hsq := sq_nonneg Qbig
    interval_cases k <;> interval_cases t <;> omega

/-- **Case `t ≥ 2`:** Two or more centers of degree `≥ 4` is impossible for all `N` to infinity. -/
lemma case_t_ge_two_g7 [DecidableRel G.Adj]
    [Nonempty V]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D)
    (ht2 : 2 ≤ (D.filter (fun d => G.degree d ≠ 3)).card) : False := by
  classical
  let D3 : Finset V := D.filter (fun h => G.degree h = 3)
  let D4 : Finset V := D.filter (fun h => G.degree h ≠ 3)
  have ht2' : 2 ≤ D4.card := ht2
  let ED3 (u : V) : Finset V := D.filter (fun h => G.degree h = 3 ∧ ∃ w, G.Adj h w ∧ G.Adj u w)
  let W : Finset V := Finset.univ \ D
  let Q (d : V) : ℕ := ∑ a ∈ G.neighborFinset d, (G.degree a - 1) ^ 2
  obtain ⟨hWpart, hDpw, hW_sum_deg, hblock_sum, hsum_sq⟩ := moore_block_identities_g7 hconn hg hdeg hwvc heff
  have hN_eq : D3.card + D4.card = D.card := finset_card_filter_split D (fun h => G.degree h = 3)
  obtain ⟨d_wit, hd_wit_mem⟩ := Finset.card_pos.mp (by omega : 0 < D4.card)
  have hk11 : 11 ≤ D3.card := deg4_center_forces_k_ge_11 hconn hg hdeg hwvc heff
    (Finset.mem_filter.mp hd_wit_mem).1 (Finset.mem_filter.mp hd_wit_mem).2
  have h2r_le_k : ∀ d ∈ D4, 2 * G.degree d ≤ D3.card := fun d hd =>
    (D3_card_bounds_g7 hconn hg hdeg hwvc heff).2 d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have hr_ge4 : ∀ d ∈ D4, 4 ≤ G.degree d := fun d hd => by
    have := hdeg d; have := (Finset.mem_filter.mp hd).2; omega
  let S : ℕ := ∑ d ∈ D4, G.degree d
  have hM_eq : W.card = 3 * D3.card + S := by
    have hsplit : ∑ d ∈ D3, G.degree d + ∑ d ∈ D4, G.degree d = ∑ d ∈ D, G.degree d :=
      Finset.sum_filter_add_sum_filter_not D (fun d => G.degree d = 3) (fun d => G.degree d)
    have hsum3 : ∑ d ∈ D3, G.degree d = 3 * D3.card := by
      rw [Finset.sum_congr rfl (fun d hd => (Finset.mem_filter.mp hd).2), Finset.sum_const, smul_eq_mul]; ring
    dsimp only [W, S] at hW_sum_deg ⊢
    omega
  have h2S_le_kt : 2 * S ≤ D3.card * D4.card := by
    calc 2 * S = ∑ d ∈ D4, 2 * G.degree d := Finset.mul_sum _ _ _
      _ ≤ ∑ _d ∈ D4, D3.card := Finset.sum_le_sum h2r_le_k
      _ = D3.card * D4.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  -- Step A: For distinct d, e ∈ D4 with unique C_d--C_e edge a ~ x:
  --   (2 * deg(d) - 2) * deg(e) ≤ k + (2 * deg(d) - 4) * (|ED3 a| + 1)
  have hpair : ∀ {d e a x}, d ∈ D4 → e ∈ D4 → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
      (2 * G.degree d - 2) * G.degree e ≤ D3.card + (2 * G.degree d - 4) * ((ED3 a).card + 1) := by
    intro d e a x hd4 he4 hde hda hex hax
    have hdD : d ∈ D := (Finset.mem_filter.mp hd4).1
    have heD : e ∈ D := (Finset.mem_filter.mp he4).1
    have he_not_D3 : e ∉ D3 := fun h => (Finset.mem_filter.mp he4).2 (Finset.mem_filter.mp h).2
    have hde_r4 : 4 ≤ G.degree d := hr_ge4 d hd4
    have he_r4 : 4 ≤ G.degree e := hr_ge4 e he4
    let Z : Finset V := (G.neighborFinset e).erase x
    let Z1 : Finset V := Z.filter (fun z => ∃ h ∈ ED3 a, ∃ u, G.Adj h u ∧ G.Adj z u)
    let Z0 : Finset V := Z.filter (fun z => ¬∃ h ∈ ED3 a, ∃ u, G.Adj h u ∧ G.Adj z u)
    have hZ_split : Z1.card + Z0.card = G.degree e - 1 := by
      have hs := finset_card_filter_split Z (fun z => ∃ h ∈ ED3 a, ∃ u, G.Adj h u ∧ G.Adj z u)
      dsimp only [Z1, Z0]
      rw [hs, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
        SimpleGraph.card_neighborFinset_eq_degree]
    -- Z1 injects into ED3 a via the unique C_e--C_h edge
    have hZ1_le : Z1.card ≤ (ED3 a).card := by
      have hphi_ex : ∀ z : V, ∃ h : V, z ∈ Z1 → h ∈ ED3 a ∧ ∃ u, G.Adj h u ∧ G.Adj z u := by
        intro z
        by_cases hz : z ∈ Z1
        · obtain ⟨h, hh, u, hhu, hzu⟩ := (Finset.mem_filter.mp hz).2
          exact ⟨h, fun _ => ⟨hh, u, hhu, hzu⟩⟩
        · exact ⟨d, fun h => (hz h).elim⟩
      choose phi hphi using hphi_ex
      have hinj : Set.InjOn phi Z1 := by
        intro z₁ hz₁ z₂ hz₂ heq
        have hez₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz₁).1).2
        have hez₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz₂).1).2
        obtain ⟨hh1m, u₁, hhu₁, hzu₁⟩ := hphi z₁ hz₁
        obtain ⟨_, u₂, hhu₂, hzu₂⟩ := hphi z₂ hz₂
        have hh₁D := (Finset.mem_filter.mp hh1m).1
        have hh₁e : phi z₁ ≠ e := fun h => he_not_D3 (h ▸ Finset.mem_filter.mpr ⟨hh₁D, (Finset.mem_filter.mp hh1m).2.1⟩)
        have hhu₂' : G.Adj (phi z₁) u₂ := by rw [heq]; exact hhu₂
        exact (efficientDom_block_at_most_one_edge hg heff heD hh₁D hh₁e.symm hez₁ hez₂ hhu₁ hhu₂' hzu₁ hzu₂).1
      calc Z1.card = (Z1.image phi).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (ED3 a).card := Finset.card_le_card fun h hh => by
            rcases Finset.mem_image.mp hh with ⟨z, hz, rfl⟩; exact (hphi z hz).1
    -- Every z ∈ Z0 has |ED3 z| ≥ 2 * (deg(d) - 1)
    have hZ0_lb : ∀ z ∈ Z0, 2 * (G.degree d - 1) ≤ (ED3 z).card := by
      intro z hz0
      have hzZ := (Finset.mem_filter.mp hz0).1
      have hno := (Finset.mem_filter.mp hz0).2
      have hzx := (Finset.mem_erase.mp hzZ).1
      have hez := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hzZ).2
      refine empty_Aa_star_lower_bound hg hdeg hwvc heff hdD heD hde hda hex hax hez hzx ?_
      intro h hhD hdegh _ _ ht u hhu hzu
      exact hno ⟨h, Finset.mem_filter.mpr ⟨hhD, hdegh, ht⟩, u, hhu, hzu⟩
    -- Sum |ED3 z| over C_e: equals k, and is ≥ 2 * deg(e) + (2*deg(d) - 4) * |Z0|!
    have hsum_e := sum_ED3_block_g7 hconn hg hdeg hwvc heff heD
    rw [Finset.erase_eq_of_notMem he_not_D3] at hsum_e
    have hZ0_sub : Z0 ⊆ G.neighborFinset e :=
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hsum_lb : 2 * G.degree e + (2 * G.degree d - 4) * Z0.card ≤ ∑ z ∈ G.neighborFinset e, (ED3 z).card := by
      have hpt : ∀ z ∈ G.neighborFinset e,
          2 + (if z ∈ Z0 then 2 * G.degree d - 4 else 0) ≤ (ED3 z).card := by
        intro z hz
        split_ifs with hz0
        · have := hZ0_lb z hz0; omega
        · exact card_ED3_ge_two hg hdeg hwvc heff heD ((SimpleGraph.mem_neighborFinset G _ _).mp hz)
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hZ0_sub,
        Finset.sum_const, smul_eq_mul] at h1
      have h2 : G.degree e * 2 = 2 * G.degree e := by ring
      have h3 : Z0.card * (2 * G.degree d - 4) = (2 * G.degree d - 4) * Z0.card := by ring
      omega
    have hZ0_ge : G.degree e ≤ Z0.card + (ED3 a).card + 1 := by omega
    have hmul : (2 * G.degree d - 4) * G.degree e ≤ (2 * G.degree d - 4) * (Z0.card + (ED3 a).card + 1) :=
      Nat.mul_le_mul_left _ hZ0_ge
    have hlin : (2 * G.degree d - 2) * G.degree e = 2 * G.degree e + (2 * G.degree d - 4) * G.degree e := by
      have : 2 * G.degree d - 2 = 2 + (2 * G.degree d - 4) := by omega
      rw [this, add_mul]
    have hexp : (2 * G.degree d - 4) * (Z0.card + (ED3 a).card + 1) =
        (2 * G.degree d - 4) * Z0.card + (2 * G.degree d - 4) * ((ED3 a).card + 1) := by ring
    have hsum_lb' : 2 * G.degree e + (2 * G.degree d - 4) * Z0.card ≤ D3.card := by
      dsimp only [D3, ED3] at hsum_e hsum_lb ⊢; omega
    omega
  -- Step B: For each d ∈ D4, lower bound ((N-1)^2 + 4kt - 8S) * Q(d) ≥ 4*(N-1)^2*(S - deg(d) - t + 1) in ℤ!
  have hQd_int : ∀ d ∈ D4,
      4 * ((D.card : ℤ) - 1) ^ 2 * ((S : ℤ) - (G.degree d : ℤ) - (D4.card : ℤ) + 1) ≤
      (((D.card : ℤ) - 1) ^ 2 + 4 * (D3.card : ℤ) * (D4.card : ℤ) - 8 * (S : ℤ)) * (Q d : ℤ) := by
    intro d hd4
    have hdD : d ∈ D := (Finset.mem_filter.mp hd4).1
    have hr4 : 4 ≤ G.degree d := hr_ge4 d hd4
    have h2rk : 2 * G.degree d ≤ D3.card := h2r_le_k d hd4
    let E4 (a : V) : Finset V := D4.filter (fun e => e ≠ d ∧ ∃ x, G.Adj e x ∧ G.Adj a x)
    -- The sets E4(a) for a ∈ C_d partition D4.erase d!
    have hpw4 : Set.PairwiseDisjoint (↑(G.neighborFinset d) : Set V) E4 := by
      intro a₁ ha₁ a₂ ha₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hda₁ := (SimpleGraph.mem_neighborFinset G _ _).mp ha₁
      have hda₂ := (SimpleGraph.mem_neighborFinset G _ _).mp ha₂
      have heD := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      have hed := (Finset.mem_filter.mp he₁).2.1
      obtain ⟨x₁, hex₁, ha₁x₁⟩ := (Finset.mem_filter.mp he₁).2.2
      obtain ⟨x₂, hex₂, ha₂x₂⟩ := (Finset.mem_filter.mp he₂).2.2
      exact hne (efficientDom_block_at_most_one_edge hg heff hdD heD hed.symm hda₁ hda₂ hex₁ hex₂ ha₁x₁ ha₂x₂).1
    have hunion4 : (G.neighborFinset d).biUnion E4 = D4.erase d := by
      ext e
      simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_filter, E4, D4]
      constructor
      · rintro ⟨_, _, ⟨heD, hne3⟩, hed, _⟩; exact ⟨hed, heD, hne3⟩
      · rintro ⟨hed, heD, hne3⟩
        obtain ⟨a, x, hda, hex, hax⟩ := quotient_complete_g7 hconn hg hdeg hwvc heff d hdD e heD hed.symm
        exact ⟨a, hda, ⟨heD, hne3⟩, hed, x, hex, hax⟩
    -- For every a ∈ C_d, |E4 a| + |ED3 a| = deg(a) - 1!
    have hsum_Ea : ∀ a ∈ G.neighborFinset d, (E4 a).card + (ED3 a).card = G.degree a - 1 := by
      intro a ha
      have hda : G.Adj d a := (SimpleGraph.mem_neighborFinset G _ _).mp ha
      have haD : a ∉ D := fun h => heff.1 d hdD a h hda
      have hdisj : Disjoint (E4 a) (ED3 a) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).2.1
      let Eall : Finset V := E4 a ∪ ED3 a
      have hpick : ∀ x : V, ∃ e : V, x ∈ (G.neighborFinset a).erase d → e ∈ Eall ∧ G.Adj e x := by
        intro x
        by_cases hx : x ∈ (G.neighborFinset a).erase d
        · have hxd := (Finset.mem_erase.mp hx).1
          have hax := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx).2
          obtain ⟨e, heD, hx_or, _⟩ := efficientDom_exists_center heff x
          rcases hx_or with hxe | hex
          · exfalso; exact hxd (hxe.trans (heff.2.2 a haD d hdD e heD hda (hxe ▸ hax.symm)).symm)
          · have hed : e ≠ d := fun h => no_cycle3 (hg.trans' (by decide)) hda hax (h ▸ hex).symm
            refine ⟨e, fun _ => ⟨?_, hex⟩⟩
            by_cases h3 : G.degree e = 3
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heD, h3, x, hex, hax⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heD, h3⟩, hed, x, hex, hax⟩)
        · exact ⟨d, fun h => (hx h).elim⟩
      choose ctr hctr using hpick
      have hbij : ((G.neighborFinset a).erase d).card = Eall.card := by
        apply Finset.card_bij (fun x _ => ctr x)
        · intro x hx; exact (hctr x hx).1
        · intro x₁ hx₁ x₂ hx₂ heq
          have hax₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₁).2
          have hax₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx₂).2
          have ⟨hc1, he1x1⟩ := hctr x₁ hx₁
          have ⟨_, he2x2⟩ := hctr x₂ hx₂
          have he1D : ctr x₁ ∈ D := by
            rcases Finset.mem_union.mp hc1 with h | h
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
            · exact (Finset.mem_filter.mp h).1
          have he1d : ctr x₁ ≠ d := fun h => no_cycle3 (hg.trans' (by decide)) hda hax₁ (h ▸ he1x1).symm
          have he1x2 : G.Adj (ctr x₁) x₂ := by rw [heq]; exact he2x2
          exact (efficientDom_block_at_most_one_edge hg heff hdD he1D he1d.symm hda hda he1x1 he1x2 hax₁ hax₂).2
        · intro e he
          have ⟨heD, hed, x, hex, hax⟩ : e ∈ D ∧ e ≠ d ∧ ∃ x, G.Adj e x ∧ G.Adj a x := by
            rcases Finset.mem_union.mp he with h | h
            · exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2.1,
                (Finset.mem_filter.mp h).2.2⟩
            · obtain ⟨x, hex, hax⟩ := (Finset.mem_filter.mp h).2.2
              have hed : e ≠ d := fun h' => efficientDom_block_indep (hg.trans' (by decide)) heff hda (h' ▸ hex) hax
              exact ⟨(Finset.mem_filter.mp h).1, hed, x, hex, hax⟩
          have hxd : x ≠ d := efficientDom_closed_disjoint heff heD hdD hed (Or.inr hex) (Or.inl rfl)
          have hxm : x ∈ (G.neighborFinset a).erase d :=
            Finset.mem_erase.mpr ⟨hxd, (SimpleGraph.mem_neighborFinset G _ _).mpr hax⟩
          refine ⟨x, hxm, ?_⟩
          have ⟨hcm, hcx⟩ := hctr x hxm
          have hcD : ctr x ∈ D := by
            rcases Finset.mem_union.mp hcm with h | h
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
            · exact (Finset.mem_filter.mp h).1
          have hxD : x ∉ D := fun h => heff.1 e heD x h hex
          exact heff.2.2 x hxD (ctr x) hcD e heD hcx hex
      rw [← Finset.card_union_of_disjoint hdisj, ← hbij,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hda.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    -- Sum hpair over e ∈ D4.erase d = (C_d).biUnion E4:
    have hsum_pair : (2 * G.degree d - 2) * (S - G.degree d) ≤
        (D3.card + 2 * G.degree d - 4) * (D4.card - 1) +
        (2 * G.degree d - 4) * ∑ a ∈ G.neighborFinset d, (E4 a).card * (ED3 a).card := by
      have hS_er : ∑ e ∈ D4.erase d, G.degree e = S - G.degree d := by
        have := Finset.add_sum_erase D4 (fun e => G.degree e) hd4
        dsimp only [S]; omega
      have h1 : ∑ a ∈ G.neighborFinset d, ∑ e ∈ E4 a, (2 * G.degree d - 2) * G.degree e ≤
          ∑ a ∈ G.neighborFinset d, ∑ _e ∈ E4 a, (D3.card + (2 * G.degree d - 4) * ((ED3 a).card + 1)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun e he => ?_
        have hda := (SimpleGraph.mem_neighborFinset G _ _).mp ha
        have he4 := (Finset.mem_filter.mp he).1
        have hed := (Finset.mem_filter.mp he).2.1
        obtain ⟨x, hex, hax⟩ := (Finset.mem_filter.mp he).2.2
        exact hpair hd4 he4 hed.symm hda hex hax
      have hlhs : ∑ a ∈ G.neighborFinset d, ∑ e ∈ E4 a, (2 * G.degree d - 2) * G.degree e =
          (2 * G.degree d - 2) * (S - G.degree d) := by
        rw [← Finset.sum_biUnion hpw4, hunion4, ← Finset.mul_sum, hS_er]
      have hsum_E4card : ∑ a ∈ G.neighborFinset d, (E4 a).card = D4.card - 1 := by
        rw [← Finset.card_biUnion hpw4, hunion4, Finset.card_erase_of_mem hd4]
      have hrhs : ∑ a ∈ G.neighborFinset d, ∑ _e ∈ E4 a, (D3.card + (2 * G.degree d - 4) * ((ED3 a).card + 1)) =
          (D3.card + 2 * G.degree d - 4) * (D4.card - 1) +
          (2 * G.degree d - 4) * ∑ a ∈ G.neighborFinset d, (E4 a).card * (ED3 a).card := by
        have hterm : ∀ a ∈ G.neighborFinset d,
            ∑ _e ∈ E4 a, (D3.card + (2 * G.degree d - 4) * ((ED3 a).card + 1)) =
            (D3.card + 2 * G.degree d - 4) * (E4 a).card + (2 * G.degree d - 4) * ((E4 a).card * (ED3 a).card) := by
          intro a _
          rw [Finset.sum_const, smul_eq_mul]
          have hsub : D3.card + 2 * G.degree d - 4 = D3.card + (2 * G.degree d - 4) := by omega
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_E4card]
      rw [hlhs, hrhs] at h1
      exact h1
    -- AM-GM: 4 * ∑_{a ∈ C_d} |E4 a| * |ED3 a| ≤ Q d
    have hamgm : 4 * ∑ a ∈ G.neighborFinset d, (E4 a).card * (ED3 a).card ≤ Q d := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← hsum_Ea a ha]
      have hsq : (0 : ℤ) ≤ ((E4 a).card : ℤ) ^ 2 + ((ED3 a).card : ℤ) ^ 2 - 2 * ((E4 a).card : ℤ) * ((ED3 a).card : ℤ) := by
        have : (((E4 a).card : ℤ) - ((ED3 a).card : ℤ)) ^ 2 =
            ((E4 a).card : ℤ) ^ 2 + ((ED3 a).card : ℤ) ^ 2 - 2 * ((E4 a).card : ℤ) * ((ED3 a).card : ℤ) := by ring
        rw [← this]; exact sq_nonneg _
      have hz : 4 * (((E4 a).card : ℤ) * ((ED3 a).card : ℤ)) ≤ (((E4 a).card : ℤ) + ((ED3 a).card : ℤ)) ^ 2 := by
        nlinarith
      exact_mod_cast hz
    -- Block Cauchy-Schwarz: deg(d) * Q d ≥ (N - 1)^2
    have hcs_d : (D.card - 1) ^ 2 ≤ G.degree d * Q d := by
      have hcs := finset_sq_sum_le_card_mul_sum_sq (G.neighborFinset d) (fun a => G.degree a - 1)
      rw [hblock_sum d hdD, SimpleGraph.card_neighborFinset_eq_degree] at hcs
      exact hcs
    -- Cast inequalities to ℤ and cancel 1/r with zero fractions!
    have hS_ge_r : G.degree d ≤ S := by
      dsimp only [S]
      exact Finset.single_le_sum (f := fun e => G.degree e) (fun _ _ => Nat.zero_le _) hd4
    let sumE : ℕ := ∑ a ∈ G.neighborFinset d, (E4 a).card * (ED3 a).card
    have hsum_pair' : (2 * G.degree d - 2) * (S - G.degree d) ≤
        (D3.card + 2 * G.degree d - 4) * (D4.card - 1) + (2 * G.degree d - 4) * sumE := hsum_pair
    have hpair_z : (2 * (G.degree d : ℤ) - 2) * ((S : ℤ) - (G.degree d : ℤ)) ≤
        ((D3.card : ℤ) + 2 * (G.degree d : ℤ) - 4) * ((D4.card : ℤ) - 1) +
        (2 * (G.degree d : ℤ) - 4) * (sumE : ℤ) := by
      have h1 : ((2 * G.degree d - 2 : ℕ) : ℤ) = 2 * (G.degree d : ℤ) - 2 := by omega
      have h2 : ((S - G.degree d : ℕ) : ℤ) = (S : ℤ) - (G.degree d : ℤ) := by omega
      have h3 : ((D3.card + 2 * G.degree d - 4 : ℕ) : ℤ) = (D3.card : ℤ) + 2 * (G.degree d : ℤ) - 4 := by omega
      have h4 : ((D4.card - 1 : ℕ) : ℤ) = (D4.card : ℤ) - 1 := by omega
      have h5 : ((2 * G.degree d - 4 : ℕ) : ℤ) = 2 * (G.degree d : ℤ) - 4 := by omega
      have hz : (((2 * G.degree d - 2) * (S - G.degree d) : ℕ) : ℤ) ≤
          (((D3.card + 2 * G.degree d - 4) * (D4.card - 1) + (2 * G.degree d - 4) * sumE : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hsum_pair'
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1, h2, h3, h4, h5] at hz
      exact hz
    have hamgm_z : 4 * (sumE : ℤ) ≤ (Q d : ℤ) := by exact_mod_cast hamgm
    have hcs_z : ((D.card : ℤ) - 1) ^ 2 ≤ (G.degree d : ℤ) * (Q d : ℤ) := by
      have hN1 : 1 ≤ D.card := by omega
      have hsub : ((D.card - 1 : ℕ) : ℤ) = (D.card : ℤ) - 1 := by omega
      have hz : (((D.card - 1) ^ 2 : ℕ) : ℤ) ≤ ((G.degree d * Q d : ℕ) : ℤ) := Int.ofNat_le.mpr hcs_d
      rw [Nat.cast_pow, Nat.cast_mul, hsub] at hz; exact hz
    exact cancel_r_inv_g7 (by exact_mod_cast hr4) (by exact_mod_cast h2rk) (by exact_mod_cast h2S_le_kt)
      hpair_z hamgm_z hcs_z
  -- Step C: Sum hQd_int over all d ∈ D4, combine with exact Moore bound, and apply the exact polynomial identity!
  have hsum_Qd_lb :
      4 * ((D.card : ℤ) - 1) ^ 2 * (((D4.card : ℤ) - 1) * ((S : ℤ) - (D4.card : ℤ))) ≤
      (((D.card : ℤ) - 1) ^ 2 + 4 * (D3.card : ℤ) * (D4.card : ℤ) - 8 * (S : ℤ)) *
        ((∑ d ∈ D4, Q d : ℕ) : ℤ) := by
    have hsum := Finset.sum_le_sum hQd_int
    have hlhs : ∑ d ∈ D4, 4 * ((D.card : ℤ) - 1) ^ 2 * ((S : ℤ) - (G.degree d : ℤ) - (D4.card : ℤ) + 1) =
        4 * ((D.card : ℤ) - 1) ^ 2 * (((D4.card : ℤ) - 1) * ((S : ℤ) - (D4.card : ℤ))) := by
      rw [← Finset.mul_sum]
      congr 1
      have hsub : ∑ d ∈ D4, ((S : ℤ) - (G.degree d : ℤ) - (D4.card : ℤ) + 1) =
          (D4.card : ℤ) * ((S : ℤ) - (D4.card : ℤ) + 1) - (S : ℤ) := by
        have hrew : ∀ d : V, ((S : ℤ) - (G.degree d : ℤ) - (D4.card : ℤ) + 1) =
            ((S : ℤ) - (D4.card : ℤ) + 1) - (G.degree d : ℤ) := fun _ => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hS_z : ∑ d ∈ D4, (G.degree d : ℤ) = (S : ℤ) := by exact_mod_cast (rfl : ∑ d ∈ D4, G.degree d = S)
        rw [hS_z]
      rw [hsub]; ring
    have hrhs : ∑ d ∈ D4, (Q d : ℤ) = ((∑ d ∈ D4, Q d : ℕ) : ℤ) := by push_cast; rfl
    rw [hlhs, ← Finset.mul_sum, hrhs] at hsum
    exact hsum
  -- Exact Moore upper bound on 3 * ∑_{d ∈ D4} Q d:
  have hsum_Qd_ub : 3 * ∑ d ∈ D4, Q d + D3.card * (D.card - 1) ^ 2 ≤ 3 * ((D.card - 1) * W.card) := by
    have hQd3 : ∀ d ∈ D3, (D.card - 1) ^ 2 ≤ 3 * Q d := by
      intro d hd3
      have hcs := finset_sq_sum_le_card_mul_sum_sq (G.neighborFinset d) (fun a => G.degree a - 1)
      rw [hblock_sum d (Finset.mem_filter.mp hd3).1, SimpleGraph.card_neighborFinset_eq_degree,
        (Finset.mem_filter.mp hd3).2] at hcs
      exact hcs
    have hD3_lb : D3.card * (D.card - 1) ^ 2 ≤ 3 * ∑ d ∈ D3, Q d := by
      calc D3.card * (D.card - 1) ^ 2 = ∑ _d ∈ D3, (D.card - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ D3, 3 * Q d := Finset.sum_le_sum hQd3
        _ = 3 * ∑ d ∈ D3, Q d := (Finset.mul_sum _ _ _).symm
    have hpart_Q : ∑ d ∈ D3, Q d + ∑ d ∈ D4, Q d = ∑ x ∈ W, (G.degree x - 1) ^ 2 := by
      dsimp only [W, Q, D3, D4]
      rw [← hWpart, Finset.sum_biUnion hDpw]
      exact Finset.sum_filter_add_sum_filter_not D (fun d => G.degree d = 3) _
    have hsq_ub : ∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ (D.card - 1) * W.card := by
      dsimp only [W] at hsum_sq ⊢
      have hN1 : 1 ≤ D.card := by omega
      have : D.card * W.card = W.card + (D.card - 1) * W.card := by
        calc D.card * W.card = (1 + (D.card - 1)) * W.card := by congr 1; omega
          _ = W.card + (D.card - 1) * W.card := by ring
      dsimp only [W] at this; omega
    omega
  -- Translate to ℤ and apply the Master Polynomial Contradiction!
  let sumQ : ℕ := ∑ d ∈ D4, Q d
  have hN_z : (D.card : ℤ) = (D3.card : ℤ) + (D4.card : ℤ) := by exact_mod_cast hN_eq.symm
  have hsum_Qd_lb' :
      4 * ((D3.card : ℤ) + (D4.card : ℤ) - 1) ^ 2 * (((D4.card : ℤ) - 1) * ((S : ℤ) - (D4.card : ℤ))) ≤
      (((D3.card : ℤ) + (D4.card : ℤ) - 1) ^ 2 + 4 * (D3.card : ℤ) * (D4.card : ℤ) - 8 * (S : ℤ)) * (sumQ : ℤ) := by
    rw [← hN_z]; exact hsum_Qd_lb
  have hsum_Qd_ub' :
      3 * (sumQ : ℤ) + (D3.card : ℤ) * ((D3.card : ℤ) + (D4.card : ℤ) - 1) ^ 2 ≤
      3 * (((D3.card : ℤ) + (D4.card : ℤ) - 1) * (3 * (D3.card : ℤ) + (S : ℤ))) := by
    have hN1 : 1 ≤ D.card := by omega
    have hsub : ((D.card - 1 : ℕ) : ℤ) = (D3.card : ℤ) + (D4.card : ℤ) - 1 := by omega
    have hM_z : (W.card : ℤ) = 3 * (D3.card : ℤ) + (S : ℤ) := by exact_mod_cast hM_eq
    have hz : ((3 * sumQ + D3.card * (D.card - 1) ^ 2 : ℕ) : ℤ) ≤
        ((3 * ((D.card - 1) * W.card) : ℕ) : ℤ) := Int.ofNat_le.mpr hsum_Qd_ub
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      hsub, hM_z] at hz
    simpa only [Nat.cast_ofNat] using hz
  exact master_poly_contradiction_g7
    (by exact_mod_cast hk11) (by exact_mod_cast ht2') (by exact_mod_cast h2S_le_kt)
    (Int.natCast_nonneg sumQ) hsum_Qd_lb' hsum_Qd_ub'

/-- **Theorem 1.3 (Connected Core):**
    No finite connected well-ve-covered graph `G` with `δ(G) ≥ 3` and `g(G) ≥ 7`
    admits an efficient dominating set. -/
theorem no_connected_girth_7_efficient_dom [DecidableRel G.Adj]
    [Nonempty V]
    (hconn : G.Connected)
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) : False := by
  classical
  let D4 : Finset V := D.filter (fun d => G.degree d ≠ 3)
  by_cases ht0 : D4.card = 0
  · exact case_t_eq_zero_g7 hconn hg hdeg hwvc heff (fun d hd => by
      by_contra hne3
      have : 0 < D4.card := Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hne3⟩⟩
      omega)
  · by_cases ht1 : D4.card = 1
    · exact case_t_eq_one_g7 hconn hg hdeg hwvc heff ht1
    · have ht2 : 2 ≤ (D.filter (fun d => G.degree d ≠ 3)).card := by dsimp only [D4] at ht0 ht1; omega
      exact case_t_ge_two_g7 hconn hg hdeg hwvc heff ht2

/-- **Theorem 1.3 (Unconditional — Dropping Connectivity):**
    No finite nonempty well-ve-covered graph `G` with `δ(G) ≥ 3` and `g(G) ≥ 7`
    admits an efficient dominating set. -/
theorem no_girth_7_efficient_dom [DecidableRel G.Adj]
    [Nonempty V]
    (hg : (7 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) : False := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C : Set V := {v : V | G.Reachable v₀ v}
  let H : SimpleGraph C := G.induce C
  have hC_ne : Nonempty C := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  -- 1. H is connected
  have hH_conn : H.Connected := by
    refine ⟨fun u w => ?_⟩
    have hreach : G.Reachable u.1 w.1 := u.2.symm.trans w.2
    obtain ⟨p⟩ := hreach
    have hp_in : ∀ x ∈ p.support, x ∈ C := fun x hx =>
      u.2.trans ⟨p.takeUntil x hx⟩
    have hlift : ∀ {a b : V} (q : G.Walk a b), (∀ x ∈ q.support, x ∈ C) →
        ∀ (ha : a ∈ C) (hb : b ∈ C), H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab q ih =>
        intro hsup ha hc
        have hb : b ∈ C := hsup b (by simp)
        have hstep : H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        have hrest := ih (fun x hx => hsup x (by simp [hx])) hb hc
        exact hstep.reachable.trans hrest
    exact hlift p hp_in u.2 w.2
  -- 2. H has egirth ≥ 7 (every cycle in H maps to a cycle of the same length in G)
  have hH_girth : (7 : ℕ∞) ≤ H.egirth := by
    rw [SimpleGraph.le_egirth]
    intro u p hp
    let emb : H ↪g G := SimpleGraph.Embedding.induce C
    have hpG : (p.map emb.toHom).IsCycle := hp.map emb.injective
    have hle : G.egirth ≤ ((p.map emb.toHom).length : ℕ∞) := hpG.egirth_le_length
    rw [SimpleGraph.Walk.length_map] at hle
    exact_mod_cast hg.trans hle
  -- 3. Every vertex in H has degree ≥ 3 (all G-neighbors of u ∈ C lie in C)
  have hH_deg : ∀ u : C, 3 ≤ H.degree u := by
    intro u
    have hcard : H.degree u = G.degree u.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset H _ _).mp hx)
      · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
      · intro y hy
        have huy : G.Adj u.1 y := (SimpleGraph.mem_neighborFinset G _ _).mp hy
        have hyC : y ∈ C := u.2.trans huy.reachable
        exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset H _ _).mpr huy, rfl⟩
    rw [hcard]; exact hdeg u.1
  -- 4. DC = D ∩ C is an efficient dominating set of H
  let DC : Finset C := D.subtype (· ∈ C)
  have hDC_eff : IsEfficientDom H DC := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu w hw hadj
      exact heff.1 u.1 (Finset.mem_subtype.mp hu) w.1 (Finset.mem_subtype.mp hw) hadj
    · intro u
      by_cases hu : u ∈ DC
      · exact Or.inl hu
      · right
        have huD : u.1 ∉ D := fun h => hu (Finset.mem_subtype.mpr h)
        rcases heff.2.1 u.1 with h | ⟨d, hdD, hdu⟩
        · exact (huD h).elim
        · have hdC : d ∈ C := u.2.trans hdu.symm.reachable
          exact ⟨⟨d, hdC⟩, Finset.mem_subtype.mpr hdD, hdu⟩
    · intro u hu d₁ hd₁ d₂ hd₂ h1 h2
      have huD : u.1 ∉ D := fun h => hu (Finset.mem_subtype.mpr h)
      exact Subtype.ext (heff.2.2 u.1 huD d₁.1 (Finset.mem_subtype.mp hd₁) d₂.1 (Finset.mem_subtype.mp hd₂) h1 h2)
  -- 5. H is well-ve-covered (extend any minimal indep ve-dom set of H by D \ C to one of G!)
  let Dout : Finset V := D.filter (· ∉ C)
  have hH_wvc : IsWellVECovered H := by
    intro S₁ S₂ hS₁ hS₂
    have hext : ∀ {S : Finset C}, IsMinIndepVEDom H S →
        IsMinIndepVEDom G (S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ Dout) := by
      intro S hS
      have hno_cross : ∀ {u w : V}, u ∈ C → w ∉ C → ¬G.Adj u w := fun hu hw hadj =>
        hw (hu.trans hadj.reachable)
      have hIndVE : IsIndepVEDom G (S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ Dout) := by
        refine ⟨?_, ?_⟩
        · -- Independent
          intro a ha b hb hadj
          rcases Finset.mem_union.mp ha with haS | haO <;> rcases Finset.mem_union.mp hb with hbS | hbO
          · rcases Finset.mem_map.mp haS with ⟨u, huS, rfl⟩
            rcases Finset.mem_map.mp hbS with ⟨w, hwS, rfl⟩
            exact hS.1.1 u huS w hwS hadj
          · rcases Finset.mem_map.mp haS with ⟨u, _, rfl⟩
            exact hno_cross u.2 (Finset.mem_filter.mp hbO).2 hadj
          · rcases Finset.mem_map.mp hbS with ⟨w, _, rfl⟩
            exact hno_cross w.2 (Finset.mem_filter.mp haO).2 hadj.symm
          · exact heff.1 a (Finset.mem_filter.mp haO).1 b (Finset.mem_filter.mp hbO).1 hadj
        · -- VE-dominating
          intro u v huv
          by_cases huC : u ∈ C
          · have hvC : v ∈ C := huC.trans huv.reachable
            rcases hS.1.2 ⟨u, huC⟩ ⟨v, hvC⟩ huv with hdom_u | hdom_v
            · left
              rcases hdom_u with huS | ⟨d, hdS, hdu⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨u, huC⟩, huS, rfl⟩))
              · exact Or.inr ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdS, rfl⟩), hdu⟩
            · right
              rcases hdom_v with hvS | ⟨d, hdS, hdv⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨v, hvC⟩, hvS, rfl⟩))
              · exact Or.inr ⟨d.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hdS, rfl⟩), hdv⟩
          · obtain ⟨d, hdD, hu_or, _⟩ := efficientDom_exists_center heff u
            have hd_notC : d ∉ C := fun hdC => by
              rcases hu_or with rfl | hdu
              · exact huC hdC
              · exact huC (hdC.trans hdu.reachable)
            left
            rcases hu_or with rfl | hdu
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdD, hd_notC⟩))
            · exact Or.inr ⟨d, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdD, hd_notC⟩), hdu⟩
      refine (isMinIndepVEDom_iff_privNbrs hIndVE).mpr ?_
      intro d hd
      rcases Finset.mem_union.mp hd with hdS | hdO
      · rcases Finset.mem_map.mp hdS with ⟨u, huS, rfl⟩
        obtain ⟨p, hp⟩ := (isMinIndepVEDom_iff_privNbrs hS.1).mp hS u huS
        simp only [privNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hp
        obtain ⟨hup, hpS, hp_no⟩ := hp
        refine ⟨p.1, ?_⟩
        simp only [privNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨hup, ?_, ?_⟩
        · intro hp_in
          rcases Finset.mem_union.mp hp_in with hpSm | hpO
          · rcases Finset.mem_map.mp hpSm with ⟨q, hqS, hqp⟩
            exact hpS (Subtype.ext hqp.symm ▸ hqS)
          · exact (Finset.mem_filter.mp hpO).2 p.2
        · intro q hq hqp
          have hqu : q ≠ u.1 := (Finset.mem_erase.mp hq).1
          rcases Finset.mem_union.mp (Finset.mem_erase.mp hq).2 with hqSm | hqO
          · rcases Finset.mem_map.mp hqSm with ⟨q', hq'S, rfl⟩
            exact hp_no q' (Finset.mem_erase.mpr ⟨fun h => hqu (congrArg Subtype.val h), hq'S⟩) hqp
          · exact hno_cross p.2 (Finset.mem_filter.mp hqO).2 hqp.symm
      · have hdD : d ∈ D := (Finset.mem_filter.mp hdO).1
        have hd_notC : d ∉ C := (Finset.mem_filter.mp hdO).2
        have hpos : 0 < (G.neighborFinset d).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg d; omega
        obtain ⟨p, hpm⟩ := Finset.card_pos.mp hpos
        have hdp : G.Adj d p := (SimpleGraph.mem_neighborFinset G _ _).mp hpm
        have hp_notC : p ∉ C := fun hpC => hd_notC (hpC.trans hdp.symm.reachable)
        refine ⟨p, ?_⟩
        simp only [privNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨hdp, ?_, ?_⟩
        · intro hp_in
          rcases Finset.mem_union.mp hp_in with hpSm | hpO
          · rcases Finset.mem_map.mp hpSm with ⟨q, _, hqp⟩
            exact hp_notC (hqp ▸ q.2)
          · exact heff.1 d hdD p (Finset.mem_filter.mp hpO).1 hdp
        · intro q hq hqp
          have hqd : q ≠ d := (Finset.mem_erase.mp hq).1
          rcases Finset.mem_union.mp (Finset.mem_erase.mp hq).2 with hqSm | hqO
          · rcases Finset.mem_map.mp hqSm with ⟨q', _, rfl⟩
            exact hno_cross q'.2 hp_notC hqp
          · exact efficientDom_closed_disjoint heff hdD (Finset.mem_filter.mp hqO).1 hqd.symm
              (Or.inr hdp) (Or.inr hqp) rfl
    have heq_card := hwvc _ _ (hext hS₁) (hext hS₂)
    have hdisj : ∀ S : Finset C, Disjoint (S.map ⟨Subtype.val, Subtype.val_injective⟩) Dout := by
      intro S; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
      exact (Finset.mem_filter.mp hx2).2 u.2
    rw [Finset.card_union_of_disjoint (hdisj S₁), Finset.card_union_of_disjoint (hdisj S₂),
      Finset.card_map, Finset.card_map] at heq_card
    omega
  exact @no_connected_girth_7_efficient_dom C _ _ H _ hC_ne hH_conn hH_girth hH_deg hH_wvc DC hDC_eff

end NoEfficientDomGirthSeven

end WellVECovered
