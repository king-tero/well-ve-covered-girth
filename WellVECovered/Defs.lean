import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Definitions and Basic Toolkit for Well-ve-Covered Graphs

This file defines vertex-edge domination, minimal independent vertex-edge dominating sets,
well-ve-covered and well-ve-dominated graphs, efficient dominating sets, private-neighbor
characterizations, and short-cycle elimination lemmas from Mathlib's `SimpleGraph.egirth`.
-/

open SimpleGraph Finset

namespace WellVECovered

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex `v` is dominated by a vertex set `D` if `v ∈ D` or `v` is adjacent to some `d ∈ D`. -/
def IsDominatedBy (D : Finset V) (v : V) : Prop :=
  v ∈ D ∨ ∃ d ∈ D, G.Adj d v

/-- A vertex set `D` is independent if no two of its vertices are adjacent. -/
def IsIndep (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ¬G.Adj u v

/-- A vertex set `D` is vertex-edge (ve-)dominating if every edge has an endpoint dominated by `D`. -/
def IsVEDominating (D : Finset V) : Prop :=
  ∀ u v : V, G.Adj u v → IsDominatedBy G D u ∨ IsDominatedBy G D v

/-- An independent ve-dominating set. -/
def IsIndepVEDom (D : Finset V) : Prop :=
  IsIndep G D ∧ IsVEDominating G D

/-- A minimal ve-dominating set (inclusion-minimal). -/
def IsMinVEDom (D : Finset V) : Prop :=
  IsVEDominating G D ∧ ∀ D' : Finset V, D' ⊂ D → ¬IsVEDominating G D'

/-- A minimal independent ve-dominating set (inclusion-minimal among independent ve-dominating sets). -/
def IsMinIndepVEDom (D : Finset V) : Prop :=
  IsIndepVEDom G D ∧ ∀ D' : Finset V, D' ⊂ D → ¬IsIndepVEDom G D'

/-- A graph is *well-ve-covered* if all minimal independent ve-dominating sets have the same size. -/
def IsWellVECovered : Prop :=
  ∀ D₁ D₂ : Finset V, IsMinIndepVEDom G D₁ → IsMinIndepVEDom G D₂ → D₁.card = D₂.card

/-- A graph is *well-ve-dominated* if all minimal ve-dominating sets have the same size. -/
def IsWellVEDominated : Prop :=
  ∀ D₁ D₂ : Finset V, IsMinVEDom G D₁ → IsMinVEDom G D₂ → D₁.card = D₂.card

/-- A proper well-ve-covered graph is well-ve-covered but not well-ve-dominated. -/
def IsProperWellVECovered : Prop :=
  IsWellVECovered G ∧ ¬IsWellVEDominated G

/-- Ordinary vertex domination: every vertex is dominated by `D`. -/
def IsDominating (D : Finset V) : Prop :=
  ∀ v : V, IsDominatedBy G D v

/-- An efficient dominating set (1-perfect independent dominating set):
    `D` is independent and every vertex has a unique representative in `D ∩ N[v]`. -/
def IsEfficientDom (D : Finset V) : Prop :=
  IsIndep G D ∧ IsDominating G D ∧
    ∀ v : V, v ∉ D → ∀ d₁ ∈ D, ∀ d₂ ∈ D, G.Adj d₁ v → G.Adj d₂ v → d₁ = d₂

/-- The private neighbors of `d` with respect to `D`: neighbors of `d` outside `D`
    with no other neighbor in `D`. -/
noncomputable def privNbrs [Fintype V] [DecidableEq V] (D : Finset V) (d : V) : Finset V := by
  classical
  exact (G.neighborFinset d).filter (fun p => p ∉ D ∧ ∀ d' ∈ D.erase d, ¬G.Adj d' p)

/-- The closed neighborhood of a vertex set `D`. -/
noncomputable def closedNhdSet [Fintype V] (D : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (IsDominatedBy G D)

end Definitions

section BasicLemmas

variable {V : Type*} {G : SimpleGraph V}

lemma isIndep_mono {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) (h : IsIndep G D₂) : IsIndep G D₁ :=
  fun u hu v hv => h u (hsub hu) v (hsub hv)

lemma isDominatedBy_mono {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) {v : V}
    (h : IsDominatedBy G D₁ v) : IsDominatedBy G D₂ v := by
  rcases h with hv | ⟨d, hd, hadj⟩
  · exact Or.inl (hsub hv)
  · exact Or.inr ⟨d, hsub hd, hadj⟩

lemma isVEDominating_iff_indep_undom {D : Finset V} :
    IsVEDominating G D ↔
      ∀ u v : V, ¬IsDominatedBy G D u → ¬IsDominatedBy G D v → ¬G.Adj u v := by
  constructor
  · intro h u v hu hv huv
    rcases h u v huv with h1 | h2
    · exact hu h1
    · exact hv h2
  · intro h u v huv
    by_contra hcon
    push Not at hcon
    exact h u v hcon.1 hcon.2 huv

lemma isMinIndepVEDom_iff_indep_and_minVEDom {D : Finset V} :
    IsMinIndepVEDom G D ↔ IsIndep G D ∧ IsMinVEDom G D := by
  constructor
  · rintro ⟨⟨hind, hve⟩, hmin⟩
    refine ⟨hind, hve, fun D' hsub hve' => ?_⟩
    exact hmin D' hsub ⟨isIndep_mono hsub.subset hind, hve'⟩
  · rintro ⟨hind, hve, hmin⟩
    exact ⟨⟨hind, hve⟩, fun D' hsub h' => hmin D' hsub h'.2⟩

theorem isWellVEDominated_imp_isWellVECovered (h : IsWellVEDominated G) : IsWellVECovered G := by
  intro D₁ D₂ h₁ h₂
  exact h D₁ D₂ (isMinIndepVEDom_iff_indep_and_minVEDom.mp h₁).2
    (isMinIndepVEDom_iff_indep_and_minVEDom.mp h₂).2

/-- Every independent ve-dominating set contains a minimal independent ve-dominating subset. -/
lemma exists_minIndepVEDom_subset {D : Finset V} (hD : IsIndepVEDom G D) :
    ∃ D' ⊆ D, IsMinIndepVEDom G D' := by
  classical
  induction hcard : D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hmin : ∀ D' : Finset V, D' ⊂ D → ¬IsIndepVEDom G D'
    · exact ⟨D, Subset.rfl, hD, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨D', hss, hD'⟩
      have hlt : D'.card < n := hcard ▸ Finset.card_lt_card hss
      rcases ih D'.card hlt hD' rfl with ⟨D'', hsub, hmin''⟩
      exact ⟨D'', hsub.trans hss.subset, hmin''⟩

/-- Every finite graph has at least one minimal independent ve-dominating set. -/
lemma exists_isMinIndepVEDom [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset V, IsMinIndepVEDom G D := by
  classical
  have hex : ∃ D : Finset V, IsIndep G D ∧ ∀ v : V, v ∉ D → ¬IsIndep G (insert v D) := by
    have hne : (Finset.univ.filter (fun D : Finset V => IsIndep G D)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsIndep]⟩⟩
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image _ Finset.card hne
    have hDind : IsIndep G D := (Finset.mem_filter.mp hDmem).2
    refine ⟨D, hDind, fun v hv hins => ?_⟩
    have hmem' : insert v D ∈ Finset.univ.filter (fun S : Finset V => IsIndep G S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩
    have hle := hDmax (insert v D) hmem'
    rw [Finset.card_insert_of_notMem hv] at hle
    omega
  rcases hex with ⟨D, hind, hmax⟩
  have hdom : IsDominating G D := by
    intro v
    by_cases hv : v ∈ D
    · exact Or.inl hv
    · right
      by_contra hno
      push Not at hno
      apply hmax v hv
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact G.ne_of_adj hxy rfl
        · exact hno y hy' hxy.symm
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hno x hx' hxy
        · exact hind x hx' y hy' hxy
  have hve : IsVEDominating G D := fun u _ _ => Or.inl (hdom u)
  obtain ⟨D', _, hmin⟩ := exists_minIndepVEDom_subset ⟨hind, hve⟩
  exact ⟨D', hmin⟩

lemma card_le_of_isIndepVEDom (hwvc : IsWellVECovered G) {D S : Finset V}
    (hD : IsMinIndepVEDom G D) (hS : IsIndepVEDom G S) : D.card ≤ S.card := by
  obtain ⟨S', hsub, hmin⟩ := exists_minIndepVEDom_subset hS
  have heq : D.card = S'.card := hwvc D S' hD hmin
  rw [heq]
  exact Finset.card_le_card hsub

lemma isMinIndepVEDom_of_card_eq (hwvc : IsWellVECovered G) {D S : Finset V}
    (hD : IsMinIndepVEDom G D) (hS : IsIndepVEDom G S) (hcard : S.card = D.card) :
    IsMinIndepVEDom G S := by
  refine ⟨hS, fun S' hss hS' => ?_⟩
  have hle := card_le_of_isIndepVEDom hwvc hD hS'
  have hlt := Finset.card_lt_card hss
  omega

lemma mem_privNbrs_iff [Fintype V] [DecidableEq V] {D : Finset V} {d p : V} :
    p ∈ privNbrs G D d ↔ G.Adj d p ∧ p ∉ D ∧ ∀ d' ∈ D.erase d, ¬G.Adj d' p := by
  classical
  simp [privNbrs, SimpleGraph.mem_neighborFinset]

/-- For an independent set `D` and `d ∈ D`, `p ∈ privNbrs G D d` iff `G.Adj d p` and
    `p` is not dominated by `D.erase d`. -/
lemma mem_privNbrs_iff_not_dom [Fintype V] [DecidableEq V] {D : Finset V} (hind : IsIndep G D)
    {d : V} (hd : d ∈ D) {p : V} :
    p ∈ privNbrs G D d ↔ G.Adj d p ∧ ¬IsDominatedBy G (D.erase d) p := by
  rw [mem_privNbrs_iff]
  constructor
  · rintro ⟨hdp, hpD, hno⟩
    refine ⟨hdp, ?_⟩
    rintro (hp | ⟨d', hd', hd'p⟩)
    · exact hpD (Finset.mem_of_mem_erase hp)
    · exact hno d' hd' hd'p
  · rintro ⟨hdp, hndom⟩
    refine ⟨hdp, fun hpD => hind d hd p hpD hdp, fun d' hd' hd'p => hndom (Or.inr ⟨d', hd', hd'p⟩)⟩

/-- Key characterization: an independent ve-dominating set `D` is minimal iff
    every `d ∈ D` has at least one private neighbor in `privNbrs G D d`. -/
lemma isMinIndepVEDom_iff_privNbrs [Fintype V] [DecidableEq V] {D : Finset V} (hD : IsIndepVEDom G D) :
    IsMinIndepVEDom G D ↔ ∀ d ∈ D, (privNbrs G D d).Nonempty := by
  constructor
  · rintro ⟨_, hmin⟩ d hd
    have hss : D.erase d ⊂ D := Finset.erase_ssubset hd
    have hnotve : ¬IsVEDominating G (D.erase d) := fun hve =>
      hmin (D.erase d) hss ⟨isIndep_mono (Finset.erase_subset d D) hD.1, hve⟩
    rw [isVEDominating_iff_indep_undom] at hnotve
    push Not at hnotve
    rcases hnotve with ⟨u, v, hu, hv, huv⟩
    rcases hD.2 u v huv with huD | hvD
    · rcases huD with hu_in | ⟨d', hd', hd'u⟩
      · have hud : u = d := by
          by_contra hne
          exact hu (Or.inl (Finset.mem_erase.mpr ⟨hne, hu_in⟩))
        subst hud
        exact ⟨v, (mem_privNbrs_iff_not_dom hD.1 hd).mpr ⟨huv, hv⟩⟩
      · have hd'eq : d' = d := by
          by_contra hne
          exact hu (Or.inr ⟨d', Finset.mem_erase.mpr ⟨hne, hd'⟩, hd'u⟩)
        subst hd'eq
        exact ⟨u, (mem_privNbrs_iff_not_dom hD.1 hd).mpr ⟨hd'u, hu⟩⟩
    · rcases hvD with hv_in | ⟨d', hd', hd'v⟩
      · have hvd : v = d := by
          by_contra hne
          exact hv (Or.inl (Finset.mem_erase.mpr ⟨hne, hv_in⟩))
        subst hvd
        exact ⟨u, (mem_privNbrs_iff_not_dom hD.1 hd).mpr ⟨huv.symm, hu⟩⟩
      · have hd'eq : d' = d := by
          by_contra hne
          exact hv (Or.inr ⟨d', Finset.mem_erase.mpr ⟨hne, hd'⟩, hd'v⟩)
        subst hd'eq
        exact ⟨v, (mem_privNbrs_iff_not_dom hD.1 hd).mpr ⟨hd'v, hv⟩⟩
  · intro hpriv
    refine ⟨hD, fun D' hss hD' => ?_⟩
    obtain ⟨d, hdD, hdD'⟩ := Finset.exists_of_ssubset hss
    obtain ⟨p, hp⟩ := hpriv d hdD
    obtain ⟨hdp, hndom⟩ := (mem_privNbrs_iff_not_dom hD.1 hdD).mp hp
    have hsub : D' ⊆ D.erase d := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxd => hdD' (hxd ▸ hx), hss.subset hx⟩
    have hnd : ¬IsDominatedBy G (D.erase d) d := by
      rintro (h1 | ⟨d', hd', hd'd⟩)
      · exact (Finset.mem_erase.mp h1).1 rfl
      · exact hD.1 d' (Finset.mem_of_mem_erase hd') d hdD hd'd
    rcases hD'.2 d p hdp with h1 | h2
    · exact hnd (isDominatedBy_mono hsub h1)
    · exact hndom (isDominatedBy_mono hsub h2)

lemma isEfficientDom_isMinIndepVEDom [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : Finset V} (heff : IsEfficientDom G D) (hnoiso : ∀ v : V, 1 ≤ G.degree v) :
    IsMinIndepVEDom G D := by
  have hD : IsIndepVEDom G D := ⟨heff.1, fun u _ _ => Or.inl (heff.2.1 u)⟩
  rw [isMinIndepVEDom_iff_privNbrs hD]
  intro d hd
  have hpos : 0 < (G.neighborFinset d).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hnoiso d
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hp
  refine ⟨p, mem_privNbrs_iff.mpr ⟨hp, fun hpD => heff.1 d hd p hpD hp, ?_⟩⟩
  intro d' hd' hd'p
  have hpD : p ∉ D := fun h => heff.1 d hd p h hp
  have heq := heff.2.2 p hpD d hd d' (Finset.mem_of_mem_erase hd') hp hd'p
  exact (Finset.mem_erase.mp hd').1 heq.symm

/-- Every vertex in an efficient dominating set has a unique closed-neighborhood center in `D`. -/
lemma efficientDom_exists_center {D : Finset V} (heff : IsEfficientDom G D) (v : V) :
    ∃ d ∈ D, (v = d ∨ G.Adj d v) ∧ ∀ d' ∈ D, (v = d' ∨ G.Adj d' v) → d' = d := by
  by_cases hv : v ∈ D
  · refine ⟨v, hv, Or.inl rfl, fun d' hd' h => ?_⟩
    rcases h with rfl | hadj
    · rfl
    · exact (heff.1 d' hd' v hv hadj).elim
  · rcases heff.2.1 v with h | ⟨d, hd, hdv⟩
    · exact (hv h).elim
    · refine ⟨d, hd, Or.inr hdv, fun d' hd' h => ?_⟩
      rcases h with rfl | hd'v
      · exact (hv hd').elim
      · exact heff.2.2 v hv d' hd' d hd hd'v hdv

lemma efficientDom_closed_disjoint {D : Finset V} (heff : IsEfficientDom G D)
    {d₁ d₂ x y : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hne : d₁ ≠ d₂)
    (hx : x = d₁ ∨ G.Adj d₁ x) (hy : y = d₂ ∨ G.Adj d₂ y) : x ≠ y := by
  rintro rfl
  obtain ⟨d, _, _, huniq⟩ := efficientDom_exists_center heff x
  exact hne ((huniq d₁ hd₁ hx).trans (huniq d₂ hd₂ hy).symm)

/-- Closed neighborhoods `N[d]` for `d ∈ D` partition `V`, giving `∑_{d ∈ D} (deg d + 1) = |V|`. -/
lemma efficientDom_sum_degree_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : Finset V} (heff : IsEfficientDom G D) :
    ∑ d ∈ D, (G.degree d + 1) = Fintype.card V := by
  classical
  have hpart : (D.biUnion (fun d => insert d (G.neighborFinset d))) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      Finset.mem_univ, iff_true]
    obtain ⟨d, hd, h, _⟩ := efficientDom_exists_center heff v
    exact ⟨d, hd, h⟩
  have hdisj : (D : Set V).PairwiseDisjoint (fun d => insert d (G.neighborFinset d)) := by
    intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    exact efficientDom_closed_disjoint heff hd₁ hd₂ hne hv₁ hv₂ rfl
  have hcard : (Finset.univ : Finset V).card = ∑ d ∈ D, (insert d (G.neighborFinset d)).card := by
    rw [← hpart, Finset.card_biUnion hdisj]
  rw [Finset.card_univ] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree-sum identity for two efficient dominating sets of equal cardinality. -/
lemma efficientDom_degree_sum_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D₁ D₂ : Finset V}
    (h₁ : IsEfficientDom G D₁) (h₂ : IsEfficientDom G D₂) (hcard : D₁.card = D₂.card) :
    ∑ d ∈ D₁ \ D₂, G.degree d = ∑ d ∈ D₂ \ D₁, G.degree d := by
  have hs1 := efficientDom_sum_degree_add_one h₁
  have hs2 := efficientDom_sum_degree_add_one h₂
  have hsum : ∑ d ∈ D₁, G.degree d = ∑ d ∈ D₂, G.degree d := by
    have h1' : ∑ d ∈ D₁, (G.degree d + 1) = (∑ d ∈ D₁, G.degree d) + D₁.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h2' : ∑ d ∈ D₂, (G.degree d + 1) = (∑ d ∈ D₂, G.degree d) + D₂.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have split1 : ∑ d ∈ D₁, G.degree d =
      (∑ d ∈ D₁ \ D₂, G.degree d) + (∑ d ∈ D₁ ∩ D₂, G.degree d) := by
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have split2 : ∑ d ∈ D₂, G.degree d =
      (∑ d ∈ D₂ \ D₁, G.degree d) + (∑ d ∈ D₁ ∩ D₂, G.degree d) := by
    rw [Finset.inter_comm,
      ← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  omega

end BasicLemmas

section ShortCycles

variable {V : Type*} {G : SimpleGraph V}

/-- General helper: a closed walk `w` of length `L < k` with `w ≠ nil` and `w.edges.Nodup`
    contradicts `k ≤ G.egirth`. -/
lemma not_circuit_of_lt_egirth {k : ℕ} (hg : (k : ℕ∞) ≤ G.egirth)
    {u : V} (w : G.Walk u u) (hne : w ≠ .nil) (hnodup : w.edges.Nodup) (hlt : w.length < k) :
    False := by
  have hcirc : w.IsCircuit := ⟨⟨hnodup⟩, hne⟩
  have hle : G.egirth ≤ w.length := hcirc.egirth_le_length
  have h1 : (k : ℕ∞) ≤ (w.length : ℕ∞) := hg.trans hle
  have h2 : k ≤ w.length := Nat.cast_le.mp h1
  omega

lemma no_cycle3 (hg : (4 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h20 : G.Adj v2 v0) : False := by
  have hne01 : v0 ≠ v1 := h01.ne
  have hne12 : v1 ≠ v2 := h12.ne
  have hne20 : v2 ≠ v0 := h20.ne
  let w : G.Walk v0 v0 := .cons h01 (.cons h12 (.cons h20 .nil))
  refine not_circuit_of_lt_egirth (k := 4) (by simpa using hg) w (by simp [w]) ?_ (by simp [w])
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
  grind

lemma no_cycle4 (hg : (5 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) : False := by
  have h01' := h01.ne; have h12' := h12.ne; have h23' := h23.ne; have h30' := h30.ne
  let w : G.Walk v0 v0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  refine not_circuit_of_lt_egirth (k := 5) (by simpa using hg) w (by simp [w]) ?_ (by simp [w])
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
  grind

lemma no_cycle5 (hg : (6 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h24 : v2 ≠ v4) : False := by
  have h01' := h01.ne; have h12' := h12.ne; have h23' := h23.ne
  have h34' := h34.ne; have h40' := h40.ne
  let w : G.Walk v0 v0 := .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil))))
  refine not_circuit_of_lt_egirth (k := 6) (by simpa using hg) w (by simp [w]) ?_ (by simp [w])
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
  grind

lemma no_cycle6 (hg : (7 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) : False := by
  let w : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  refine not_circuit_of_lt_egirth (k := 7) (by simpa using hg) w (by simp [w]) ?_ (by simp [w])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
  grind

lemma no_cycle7 (hg : (8 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 v5 v6 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h60 : G.Adj v6 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6] : List V).Nodup) : False := by
  let w : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h60 .nil))))))
  refine not_circuit_of_lt_egirth (k := 8) (by simpa using hg) w (by simp [w]) ?_ (by simp [w])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
  grind

end ShortCycles

end WellVECovered
