import WellVECovered.Defs

/-!
# Efficient Domination at Girth ≥ 8 (Foundational Structural Lemmas)

This file formalizes from scratch the foundational structural properties of well-ve-covered graphs
of high girth (corresponding to Section 3 of Büyükçolak and Kuenzel, arXiv:2612.08962), so that our
main theorems carry zero external unproved hypotheses:

* `efficientDom_block_indep`, `efficientDom_block_at_most_one_edge` (girth ≥ 7): blocks of an
  efficient dominating set are independent and joined by at most one edge.
* `indep_dom_isEfficientDom` (girth ≥ 6): every independent dominating set of size `γ` is efficient.
* `exists_efficient_dom` (girth ≥ 8, no isolated vertices): every well-ve-covered graph without
  isolated vertices and with girth ≥ 8 admits an efficient dominating set.
* `exists_deg_two_center` (girth ≥ 8, `δ ≥ 2`): every efficient dominating set of a nonempty
  well-ve-covered graph with `δ ≥ 2` and girth ≥ 8 contains a vertex of degree 2.
-/

open SimpleGraph Finset

namespace WellVECovered

variable {V : Type*} [Fintype V] [DecidableEq V]

section BlocksAndEfficiency

variable {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- Every block `C_h = N(h)` of an efficient dominating set is independent (needs girth ≥ 4). -/
lemma efficientDom_block_indep (hg : (4 : ℕ∞) ≤ G.egirth) {D : Finset V}
    (_heff : IsEfficientDom G D) {h u v : V} (hu : G.Adj h u) (hv : G.Adj h v) :
    ¬G.Adj u v :=
  fun huv => no_cycle3 (hg.trans' (by decide)) hu huv hv.symm

omit [Fintype V] in
/-- Between distinct blocks `C_{h₁}` and `C_{h₂}` of an efficient dominating set, there is at most
    one edge (needs girth ≥ 7). -/
lemma efficientDom_block_at_most_one_edge (hg : (7 : ℕ∞) ≤ G.egirth) {D : Finset V}
    (heff : IsEfficientDom G D) {h₁ h₂ u₁ u₂ v₁ v₂ : V}
    (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D) (hne : h₁ ≠ h₂)
    (hu₁ : G.Adj h₁ u₁) (hu₂ : G.Adj h₁ u₂) (hv₁ : G.Adj h₂ v₁) (hv₂ : G.Adj h₂ v₂)
    (he₁ : G.Adj u₁ v₁) (he₂ : G.Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hdisj : ∀ x y, (x = h₁ ∨ G.Adj h₁ x) → (y = h₂ ∨ G.Adj h₂ y) → x ≠ y :=
    fun x y hx hy => efficientDom_closed_disjoint heff hh₁ hh₂ hne hx hy
  by_cases hu : u₁ = u₂
  · subst hu
    refine ⟨rfl, ?_⟩
    by_contra hv
    exact no_cycle4 (hg.trans' (by decide)) he₁ hv₁.symm hv₂ he₂.symm
      (hdisj u₁ h₂ (Or.inr hu₁) (Or.inl rfl)) hv
  · by_cases hv : v₁ = v₂
    · subst hv
      exact (no_cycle4 (hg.trans' (by decide)) hu₁ he₁ he₂.symm hu₂.symm
        (hdisj h₁ v₁ (Or.inl rfl) (Or.inr hv₁)) hu).elim
    · exfalso
      refine no_cycle6 (hg.trans' (by decide)) hu₁ he₁ hv₁.symm hv₂ he₂.symm hu₂.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hu₁.ne, hdisj h₁ v₁ (Or.inl rfl) (Or.inr hv₁), hne,
          hdisj h₁ v₂ (Or.inl rfl) (Or.inr hv₂), hu₂.ne⟩,
        ⟨hdisj u₁ v₁ (Or.inr hu₁) (Or.inr hv₁), hdisj u₁ h₂ (Or.inr hu₁) (Or.inl rfl),
          hdisj u₁ v₂ (Or.inr hu₁) (Or.inr hv₂), hu⟩,
        ⟨hv₁.symm.ne, hv, (hdisj u₂ v₁ (Or.inr hu₂) (Or.inr hv₁)).symm⟩,
        ⟨hv₂.ne, (hdisj u₂ h₂ (Or.inr hu₂) (Or.inl rfl)).symm⟩,
        (hdisj u₂ v₂ (Or.inr hu₂) (Or.inr hv₂)).symm⟩

omit [Fintype V] in
/-- Lemma 3.5: At girth ≥ 6, every independent dominating set of the minimal cardinality is
    efficient. -/
lemma indep_dom_isEfficientDom [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    (hwvc : IsWellVECovered G) {D₀ D : Finset V}
    (hD₀ : IsMinIndepVEDom G D₀) (hind : IsIndep G D) (hdom : IsDominating G D)
    (hcard : D.card = D₀.card) : IsEfficientDom G D := by
  classical
  refine ⟨hind, hdom, fun x hx d₁ hd₁ d₂ hd₂ h₁ h₂ => ?_⟩
  by_contra hne
  let U : Finset V := D.filter (fun d => G.Adj d x)
  have hUsub : U ⊆ D := Finset.filter_subset _ _
  have hd₁U : d₁ ∈ U := Finset.mem_filter.mpr ⟨hd₁, h₁⟩
  have hd₂U : d₂ ∈ U := Finset.mem_filter.mpr ⟨hd₂, h₂⟩
  have hUcard : 2 ≤ U.card := Finset.one_lt_card.mpr ⟨d₁, hd₁U, d₂, hd₂U, hne⟩
  let S : Finset V := insert x (D \ U)
  have hxnot : x ∉ D \ U := fun h => hx (Finset.mem_sdiff.mp h).1
  have hScard : S.card < D₀.card := by
    have hUle : U.card ≤ D.card := Finset.card_le_card hUsub
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_sdiff_of_subset hUsub]
    omega
  have hSind : IsIndep G S := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.ne_of_adj hab rfl
      · have hbD : b ∈ D := (Finset.mem_sdiff.mp hb').1
        have hbU : b ∉ U := (Finset.mem_sdiff.mp hb').2
        exact hbU (Finset.mem_filter.mpr ⟨hbD, hab.symm⟩)
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · have haD : a ∈ D := (Finset.mem_sdiff.mp ha').1
        have haU : a ∉ U := (Finset.mem_sdiff.mp ha').2
        exact haU (Finset.mem_filter.mpr ⟨haD, hab⟩)
      · exact hind a (Finset.mem_sdiff.mp ha').1 b (Finset.mem_sdiff.mp hb').1 hab
  have hSve : IsVEDominating G S := by
    rw [isVEDominating_iff_indep_undom]
    intro u v hu hv huv
    have hux : u ≠ x := fun h => hu (Or.inl (h ▸ Finset.mem_insert_self _ _))
    have hvx : v ≠ x := fun h => hv (Or.inl (h ▸ Finset.mem_insert_self _ _))
    have getU : ∀ w, ¬IsDominatedBy G S w → ∃ d ∈ U, G.Adj d w := by
      intro w hw
      rcases hdom w with hwD | ⟨d, hdD, hdw⟩
      · by_cases hwU : w ∈ U
        · exact (hw (Or.inr ⟨x, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hwU).2.symm⟩)).elim
        · exact (hw (Or.inl (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hwD, hwU⟩)))).elim
      · by_cases hdU : d ∈ U
        · exact ⟨d, hdU, hdw⟩
        · exact (hw (Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hdD, hdU⟩), hdw⟩)).elim
    obtain ⟨du, hduU, hduu⟩ := getU u hu
    obtain ⟨dv, hdvU, hdvv⟩ := getU v hv
    have hduD : du ∈ D := (Finset.mem_filter.mp hduU).1
    have hdvD : dv ∈ D := (Finset.mem_filter.mp hdvU).1
    have hdux : G.Adj du x := (Finset.mem_filter.mp hduU).2
    have hdvx : G.Adj dv x := (Finset.mem_filter.mp hdvU).2
    by_cases hdeq : du = dv
    · subst hdeq
      exact no_cycle3 (hg.trans' (by decide)) hduu huv hdvv.symm
    · have huD : u ∉ D := fun h => hind du hduD u h hduu
      have hvD : v ∉ D := fun h => hind dv hdvD v h hdvv
      have hne_ux : u ≠ x := hux
      have hne_vx : v ≠ x := hvx
      have hne_uv : u ≠ v := huv.ne
      have hne_du_v : du ≠ v := fun h => hvD (h ▸ hduD)
      have hne_dv_u : dv ≠ u := fun h => huD (h ▸ hdvD)
      exact no_cycle5 (hg.trans' (by decide)) hdux hdvx.symm hdvv huv.symm hduu.symm
        hdeq hne_du_v hne_vx.symm hne_ux.symm hne_dv_u
  have hle := card_le_of_isIndepVEDom hwvc hD₀ ⟨hSind, hSve⟩
  omega

end BlocksAndEfficiency

section DominationBridge

variable {G : SimpleGraph V}

/-- Minimal independent ve-dominating sets maximizing `|N[D]|`. -/
def MaxNhdSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsMinIndepVEDom G D ∧
    ∀ D' : Finset V, IsMinIndepVEDom G D' → (closedNhdSet G D').card ≤ (closedNhdSet G D).card

/-- Private neighbors of `v` that have at least one neighbor in `Z = V \ N[D]`. -/
noncomputable def activePriv (G : SimpleGraph V) (D : Finset V) (v : V) : Finset V := by
  classical
  exact (privNbrs G D v).filter (fun p => ∃ z, ¬IsDominatedBy G D z ∧ G.Adj p z)

omit [DecidableEq V] in
lemma exists_maxNhdSet (G : SimpleGraph V) : ∃ D : Finset V, MaxNhdSet G D := by
  classical
  obtain ⟨D₀, hD₀⟩ := exists_isMinIndepVEDom G
  have hne : (Finset.univ.filter (fun D : Finset V => IsMinIndepVEDom G D)).Nonempty :=
    ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₀⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image _ (fun D => (closedNhdSet G D).card) hne
  exact ⟨D, (Finset.mem_filter.mp hDmem).2, fun D' hD' =>
    hDmax D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'⟩)⟩

lemma mem_activePriv_iff {D : Finset V} {v p : V} :
    p ∈ activePriv G D v ↔
      p ∈ privNbrs G D v ∧ ∃ z, ¬IsDominatedBy G D z ∧ G.Adj p z := by
  classical
  simp [activePriv]

lemma activePriv_subset_privNbrs (D : Finset V) (v : V) :
    activePriv G D v ⊆ privNbrs G D v := by
  classical
  exact Finset.filter_subset _ _

/-- Step 1 of Proposition 3.4: Singleton private-neighbor swaps. -/
lemma singleton_priv_swap [DecidableRel G.Adj] (hwvc : IsWellVECovered G)
    {D : Finset V} (hmax : MaxNhdSet G D) {v p : V} (hv : v ∈ D)
    (huniq : privNbrs G D v = {p}) :
    let D' := insert p (D.erase v)
    MaxNhdSet G D' ∧ closedNhdSet G D' = closedNhdSet G D ∧
      (∀ z, ¬IsDominatedBy G D z → ¬G.Adj p z) ∧
      (∀ x, IsDominatedBy G D' x ↔ IsDominatedBy G D x) := by
  classical
  intro D'
  have hDmin : IsMinIndepVEDom G D := hmax.1
  have hDind : IsIndep G D := hDmin.1.1
  have hp_mem : p ∈ privNbrs G D v := huniq ▸ Finset.mem_singleton_self p
  obtain ⟨hvp, hpD, hpno⟩ := mem_privNbrs_iff.mp hp_mem
  have hpnoter : p ∉ D.erase v := fun h => hpD (Finset.mem_of_mem_erase h)
  have hD'ind : IsIndep G D' := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.ne_of_adj hab rfl
      · exact hpno b hb' hab.symm
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hpno a ha' hab
      · exact hDind a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
  have hdom_sub : ∀ x, IsDominatedBy G D x → IsDominatedBy G D' x := by
    intro x hx
    rcases hx with hxD | ⟨d, hdD, hdx⟩
    · by_cases hxv : x = v
      · subst hxv
        exact Or.inr ⟨p, Finset.mem_insert_self _ _, hvp.symm⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hxD⟩))
    · by_cases hdv : d = v
      · subst d
        by_cases hxp : x = p
        · subst hxp
          exact Or.inl (Finset.mem_insert_self _ _)
        · -- x is adjacent to v, x ≠ p, so x ∉ privNbrs G D v = {p}
          have hxnotpriv : x ∉ privNbrs G D v := by
            rw [huniq, Finset.mem_singleton]
            exact hxp
          rw [mem_privNbrs_iff_not_dom hDind hv] at hxnotpriv
          push Not at hxnotpriv
          exact isDominatedBy_mono (Finset.subset_insert p (D.erase v)) (hxnotpriv hdx)
      · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv, hdD⟩), hdx⟩
  have hD've : IsVEDominating G D' := fun u w huw =>
    (hDmin.1.2 u w huw).imp (hdom_sub u) (hdom_sub w)
  have hD'card : D'.card = D.card := by
    rw [Finset.card_insert_of_notMem hpnoter, Finset.card_erase_of_mem hv]
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hD'min : IsMinIndepVEDom G D' :=
    isMinIndepVEDom_of_card_eq hwvc hDmin ⟨hD'ind, hD've⟩ hD'card
  have hsub_nhd : closedNhdSet G D ⊆ closedNhdSet G D' := by
    intro x hx
    simp only [closedNhdSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hdom_sub x hx
  have hle_nhd : (closedNhdSet G D').card ≤ (closedNhdSet G D).card := hmax.2 D' hD'min
  have heq_nhd : closedNhdSet G D' = closedNhdSet G D :=
    (Finset.eq_of_subset_of_card_le hsub_nhd hle_nhd).symm
  have hdom_iff : ∀ x, IsDominatedBy G D' x ↔ IsDominatedBy G D x := by
    intro x
    have := Finset.ext_iff.mp heq_nhd x
    simpa [closedNhdSet] using this
  have hnoZ : ∀ z, ¬IsDominatedBy G D z → ¬G.Adj p z := by
    intro z hz hpz
    have hdom' : IsDominatedBy G D' z := Or.inr ⟨p, Finset.mem_insert_self _ _, hpz⟩
    exact hz ((hdom_iff z).mp hdom')
  refine ⟨⟨hD'min, fun S hS => heq_nhd.symm ▸ hmax.2 S hS⟩, heq_nhd, hnoZ, hdom_iff⟩

/-- Helper for Step 2a/2b: When `d ∈ D \ {v}` has `privNbrs G D d = {t}`, swapping `d ↦ t`
    and if `q ∈ privNbrs G D v` is adjacent to `t`, then `privNbrs G D' v = (privNbrs G D v).erase q`
    (assuming girth ≥ 6). -/
lemma singleton_swap_shrinks_priv [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    (hwvc : IsWellVECovered G) {D : Finset V} (hmax : MaxNhdSet G D)
    {v d t q : V} (hv : v ∈ D) (hd : d ∈ D) (hdv : d ≠ v)
    (huniq : privNbrs G D d = {t}) (hq : q ∈ privNbrs G D v) (hqt : G.Adj q t) :
    let D' := insert t (D.erase d)
    MaxNhdSet G D' ∧ v ∈ D' ∧
      privNbrs G D' v = (privNbrs G D v).erase q ∧
      activePriv G D' v = (activePriv G D v).erase q := by
  classical
  intro D'
  have hDind := hmax.1.1.1
  obtain ⟨hmax', _, _, hdom_iff⟩ := singleton_priv_swap hwvc hmax hd huniq
  have hvD' : v ∈ D' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv.symm, hv⟩)
  have ht_mem : t ∈ privNbrs G D d := huniq ▸ Finset.mem_singleton_self t
  obtain ⟨hdt, htD, htno⟩ := mem_privNbrs_iff.mp ht_mem
  obtain ⟨hvq, hqD, hqno⟩ := mem_privNbrs_iff.mp hq
  have hpriv_eq : privNbrs G D' v = (privNbrs G D v).erase q := by
    ext x
    rw [mem_privNbrs_iff_not_dom hmax'.1.1.1 hvD', Finset.mem_erase,
      mem_privNbrs_iff_not_dom hDind hv]
    constructor
    · rintro ⟨hvx, hnd'⟩
      have hxq : x ≠ q := by
        rintro rfl
        exact hnd' (Or.inr ⟨t, Finset.mem_erase.mpr ⟨fun htv => htD (htv ▸ hv),
          Finset.mem_insert_self _ _⟩, hqt.symm⟩)
      refine ⟨hxq, hvx, ?_⟩
      rintro (hx_in | ⟨d', hd', hd'x⟩)
      · exact hDind v hv x (Finset.mem_of_mem_erase hx_in) hvx
      · by_cases hd'd : d' = d
        · subst d'
          -- 5-cycle v - x - d - t - q - v
          have hne_vx : v ≠ x := hvx.ne
          have hne_xd : x ≠ d := hd'x.symm.ne
          have hne_dt : d ≠ t := hdt.ne
          have hne_tq : t ≠ q := hqt.symm.ne
          have hne_qv : q ≠ v := hvq.symm.ne
          have hne_xt : x ≠ t := fun h => htno v (Finset.mem_erase.mpr ⟨hdv.symm, hv⟩) (h ▸ hvx)
          have hne_vt : v ≠ t := fun h => htD (h ▸ hv)
          have hne_dq : d ≠ q := fun h => hqD (h ▸ hd)
          exact no_cycle5 (hg.trans' (by decide)) hvx hd'x.symm hdt hqt.symm hvq.symm
            hdv.symm hne_vt hne_xt hxq hne_dq
        · exact hnd' (Or.inr ⟨d', Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd').1,
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hd'd, Finset.mem_of_mem_erase hd'⟩)⟩,
            hd'x⟩)
    · rintro ⟨hxq, hvx, hnd⟩
      refine ⟨hvx, ?_⟩
      rintro (hx_in | ⟨d', hd', hd'x⟩)
      · have hxD' := Finset.mem_of_mem_erase hx_in
        exact hmax'.1.1.1 v hvD' x hxD' hvx
      · have hd'ne : d' ≠ v := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hd') with hd't | hd'er
        · subst d'
          -- d' = t, so t ~ x, giving 4-cycle v - q - t - x - v
          have hvt : v ≠ t := fun h => htD (h ▸ hv)
          exact no_cycle4 (hg.trans' (by decide)) hvq hqt hd'x hvx.symm hvt hxq.symm
        · exact hnd (Or.inr ⟨d', Finset.mem_erase.mpr ⟨hd'ne, Finset.mem_of_mem_erase hd'er⟩, hd'x⟩)
  have hact_eq : activePriv G D' v = (activePriv G D v).erase q := by
    ext x
    simp only [mem_activePriv_iff, Finset.mem_erase, hpriv_eq]
    constructor
    · rintro ⟨⟨hxq, hxpriv⟩, z, hz', hxz⟩
      exact ⟨hxq, hxpriv, z, fun hz => hz' ((hdom_iff z).mpr hz), hxz⟩
    · rintro ⟨hxq, hxpriv, z, hz, hxz⟩
      exact ⟨⟨hxq, hxpriv⟩, z, fun hz' => hz ((hdom_iff z).mp hz'), hxz⟩
  exact ⟨hmax', hvD', hpriv_eq, hact_eq⟩

/-- Step 2a of Proposition 3.4: At girth ≥ 8, no `(D, v)` with `MaxNhdSet G D` and `v ∈ D`
    has `(activePriv G D v).card = 1`. -/
lemma activePriv_card_ne_one [DecidableRel G.Adj] (hg : (8 : ℕ∞) ≤ G.egirth)
    (hwvc : IsWellVECovered G) :
    ∀ D : Finset V, MaxNhdSet G D → ∀ v ∈ D, (activePriv G D v).card ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  -- Choose (D, v) with MaxNhdSet G D, v ∈ D, |A_v| = 1 minimizing |E_v|
  let P : Finset (Finset V × V) :=
    (Finset.univ : Finset (Finset V × V)).filter
      (fun x => MaxNhdSet G x.1 ∧ x.2 ∈ x.1 ∧ (activePriv G x.1 x.2).card = 1)
  have hPne : P.Nonempty := by
    rcases hcon with ⟨D, hmax, v, hv, hcard⟩
    exact ⟨(D, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hv, hcard⟩⟩
  obtain ⟨⟨D, v⟩, hDvMem, hDvMin⟩ := Finset.exists_min_image P (fun x => (privNbrs G x.1 x.2).card) hPne
  obtain ⟨hmax, hv, hA1⟩ := (Finset.mem_filter.mp hDvMem).2
  dsimp only at hmax hv hA1 hDvMin
  have hDmin := hmax.1
  have hDind := hDmin.1.1
  have hDve := hDmin.1.2
  obtain ⟨p, hpA⟩ := Finset.card_eq_one.mp hA1
  have hp_inA : p ∈ activePriv G D v := hpA ▸ Finset.mem_singleton_self p
  obtain ⟨hp_priv, z, hzZ, hpz⟩ := mem_activePriv_iff.mp hp_inA
  obtain ⟨hvp, hpD, hpno⟩ := mem_privNbrs_iff.mp hp_priv
  -- By Step 1, |E_v| ≥ 2
  have hEge2 : 2 ≤ (privNbrs G D v).card := by
    have hpos : 1 ≤ (privNbrs G D v).card := Finset.card_pos.mpr ⟨p, hp_priv⟩
    by_contra hlt
    have heq1 : (privNbrs G D v).card = 1 := by omega
    have hsing : privNbrs G D v = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_priv, fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp heq1
        have h1 := Finset.mem_singleton.mp (hy ▸ hx)
        have h2 := Finset.mem_singleton.mp (hy ▸ hp_priv)
        exact h1.trans h2.symm⟩
    have hnoZ := (singleton_priv_swap hwvc hmax hv hsing).2.2.1
    exact hnoZ z hzZ hpz
  -- Pick q ∈ E_v \ {p}
  have hEer : ((privNbrs G D v).erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp_priv]; omega
  obtain ⟨q, hqer⟩ := hEer
  have hqp : q ≠ p := (Finset.mem_erase.mp hqer).1
  have hq_priv : q ∈ privNbrs G D v := (Finset.mem_erase.mp hqer).2
  obtain ⟨hvq, hqD, hqno⟩ := mem_privNbrs_iff.mp hq_priv
  -- q ∉ A_v so q has no neighbor in Z
  have hq_notA : q ∉ activePriv G D v := by rw [hpA, Finset.mem_singleton]; exact hqp
  have hqnoZ : ∀ w, ¬IsDominatedBy G D w → ¬G.Adj q w := by
    intro w hw hqw
    exact hq_notA (mem_activePriv_iff.mpr ⟨hq_priv, w, hw, hqw⟩)
  -- Subclaim: no d ∈ D \ {v} with E_d = {t} has q ~ t
  have hno_sing_adj : ∀ d ∈ D.erase v, ∀ t, privNbrs G D d = {t} → ¬G.Adj q t := by
    intro d hd t huniq hqt
    have hdD := Finset.mem_of_mem_erase hd
    have hdv := (Finset.mem_erase.mp hd).1
    obtain ⟨hmax', hv', hpriv', hact'⟩ :=
      singleton_swap_shrinks_priv (hg.trans' (by decide)) hwvc hmax hv hdD hdv huniq hq_priv hqt
    have hA'1 : (activePriv G (insert t (D.erase d)) v).card = 1 := by
      rw [hact', Finset.erase_eq_of_notMem hq_notA, hA1]
    have hmemP : (insert t (D.erase d), v) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax', hv', hA'1⟩
    have hle := hDvMin (insert t (D.erase d), v) hmemP
    rw [hpriv', Finset.card_erase_of_mem hq_priv] at hle
    omega
  -- Construct D* = insert z (insert q (D.erase v)) of size |D| + 1
  let Dstar : Finset V := insert z (insert q (D.erase v))
  have hzD : z ∉ D := fun h => hzZ (Or.inl h)
  have hzq : z ≠ q := fun h => hzZ (h ▸ Or.inr ⟨v, hv, hvq⟩)
  have hzq_notadj : ¬G.Adj z q := fun h => hqnoZ z hzZ h.symm
  have hz_not_dom : ∀ d ∈ D, ¬G.Adj d z := fun d hd hdz => hzZ (Or.inr ⟨d, hd, hdz⟩)
  have hDstar_ind : IsIndep G Dstar := by
    intro a ha b hb hab
    simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at ha hb
    rcases ha with rfl | rfl | ⟨hav, haD⟩
    · rcases hb with rfl | rfl | ⟨hbv, hbD⟩
      · exact G.ne_of_adj hab rfl
      · exact hzq_notadj hab
      · exact hz_not_dom b hbD hab.symm
    · rcases hb with rfl | rfl | ⟨hbv, hbD⟩
      · exact hzq_notadj hab.symm
      · exact G.ne_of_adj hab rfl
      · exact hqno b (Finset.mem_erase.mpr ⟨hbv, hbD⟩) hab.symm
    · rcases hb with rfl | rfl | ⟨hbv, hbD⟩
      · exact hz_not_dom a haD hab
      · exact hqno a (Finset.mem_erase.mpr ⟨hav, haD⟩) hab
      · exact hDind a haD b hbD hab
  have hDstar_ve : IsVEDominating G Dstar := by
    rw [isVEDominating_iff_indep_undom]
    intro a b ha hb hab
    -- Every vertex undominated by Dstar is either in Z or in E_v \ {p, q}
    have hclassify : ∀ w, ¬IsDominatedBy G Dstar w →
        ¬IsDominatedBy G D w ∨ (w ∈ privNbrs G D v ∧ w ≠ p ∧ w ≠ q) := by
      intro w hw
      by_cases hwD : IsDominatedBy G D w
      · right
        have hwp : w ≠ p := fun h => hw (Or.inr ⟨z, Finset.mem_insert_self _ _, h ▸ hpz.symm⟩)
        have hwq : w ≠ q := fun h => hw (Or.inl (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)))
        have hwv : w ≠ v := fun h => hw (Or.inr ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h ▸ hvq.symm⟩)
        have hnd : ¬IsDominatedBy G (D.erase v) w := fun h =>
          hw (isDominatedBy_mono (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) h)
        rcases hwD with hw_in | ⟨d, hdD, hdw⟩
        · exact (hnd (Or.inl (Finset.mem_erase.mpr ⟨hwv, hw_in⟩))).elim
        · have hdv : d = v := by
            by_contra hne
            exact hnd (Or.inr ⟨d, Finset.mem_erase.mpr ⟨hne, hdD⟩, hdw⟩)
          subst hdv
          exact ⟨(mem_privNbrs_iff_not_dom hDind hv).mpr ⟨hdw, hnd⟩, hwp, hwq⟩
      · exact Or.inl hwD
    rcases hclassify a ha with haZ | ⟨haE, hap, haq⟩
    · rcases hclassify b hb with hbZ | ⟨hbE, hbp, hbq⟩
      · exact (isVEDominating_iff_indep_undom.mp hDve) a b haZ hbZ hab
      · have hbA : b ∈ activePriv G D v := mem_activePriv_iff.mpr ⟨hbE, a, haZ, hab.symm⟩
        rw [hpA, Finset.mem_singleton] at hbA
        exact hbp hbA
    · rcases hclassify b hb with hbZ | ⟨hbE, hbp, hbq⟩
      · have haA : a ∈ activePriv G D v := mem_activePriv_iff.mpr ⟨haE, b, hbZ, hab⟩
        rw [hpA, Finset.mem_singleton] at haA
        exact hap haA
      · exact no_cycle3 (hg.trans' (by decide)) (mem_privNbrs_iff.mp haE).1 hab (mem_privNbrs_iff.mp hbE).1.symm
  -- Show Dstar is minimal by checking every element has a private neighbor
  have hDstar_min : IsMinIndepVEDom G Dstar := by
    rw [isMinIndepVEDom_iff_privNbrs ⟨hDstar_ind, hDstar_ve⟩]
    intro x hx
    simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with hxz | hxq | ⟨hxv, hxD⟩
    · subst x
      -- x = z: p is a private neighbor of z in Dstar
      refine ⟨p, (mem_privNbrs_iff_not_dom hDstar_ind (Finset.mem_insert_self _ _)).mpr ⟨hpz.symm, ?_⟩⟩
      rintro (hp_in | ⟨d', hd', hd'p⟩)
      · have hp' := Finset.mem_of_mem_erase hp_in
        simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hp'
        rcases hp' with hpz' | hpq' | ⟨_, hpD'⟩
        · exact (Finset.mem_erase.mp hp_in).1 hpz'
        · exact hqp hpq'.symm
        · exact hpD hpD'
      · have hd'ne : d' ≠ z := (Finset.mem_erase.mp hd').1
        have hd'm := Finset.mem_of_mem_erase hd'
        simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hd'm
        rcases hd'm with hd'z | hd'q | ⟨hd'v, hd'D⟩
        · exact hd'ne hd'z
        · subst d'
          exact no_cycle3 (hg.trans' (by decide)) hvq hd'p hvp.symm
        · exact hpno d' (Finset.mem_erase.mpr ⟨hd'v, hd'D⟩) hd'p
    · subst x
      -- x = q: v is a private neighbor of q in Dstar
      refine ⟨v, (mem_privNbrs_iff_not_dom hDstar_ind
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).mpr ⟨hvq.symm, ?_⟩⟩
      rintro (hv_in | ⟨d', hd', hd'v⟩)
      · have hv' := Finset.mem_of_mem_erase hv_in
        simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hv'
        rcases hv' with hvz' | hvq' | ⟨hvv, _⟩
        · exact hzD (hvz' ▸ hv)
        · exact (Finset.mem_erase.mp hv_in).1 hvq'
        · exact hvv rfl
      · have hd'ne : d' ≠ q := (Finset.mem_erase.mp hd').1
        have hd'm := Finset.mem_of_mem_erase hd'
        simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hd'm
        rcases hd'm with hd'z | hd'q | ⟨_, hd'D⟩
        · exact hz_not_dom v hv (hd'z ▸ hd'v.symm)
        · exact hd'ne hd'q
        · exact hDind d' hd'D v hv hd'v
    · -- x = d ∈ D \ {v}: find u ∈ E_d with no neighbor in {z, q}
      have hEd_ne : (privNbrs G D x).Nonempty :=
        (isMinIndepVEDom_iff_privNbrs hDmin.1).mp hDmin x hxD
      by_cases h1 : (privNbrs G D x).card = 1
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
        have ht_in : t ∈ privNbrs G D x := ht ▸ Finset.mem_singleton_self t
        obtain ⟨hxt, htD, htno⟩ := mem_privNbrs_iff.mp ht_in
        have hnoZ_t := (singleton_priv_swap hwvc hmax hxD ht).2.2.1 z hzZ
        have hnoq_t := hno_sing_adj x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) t ht
        refine ⟨t, (mem_privNbrs_iff_not_dom hDstar_ind
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hxD⟩)))).mpr
          ⟨hxt, ?_⟩⟩
        rintro (ht_m | ⟨d', hd', hd't⟩)
        · have hm := Finset.mem_of_mem_erase ht_m
          simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hm
          rcases hm with rfl | rfl | ⟨_, htD'⟩
          · exact hzZ (Or.inr ⟨x, hxD, hxt⟩)
          · exact hqno x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) hxt
          · exact htD htD'
        · have hd'ne : d' ≠ x := (Finset.mem_erase.mp hd').1
          have hm := Finset.mem_of_mem_erase hd'
          simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hm
          rcases hm with rfl | rfl | ⟨_, hd'D⟩
          · exact hnoZ_t hd't.symm
          · exact hnoq_t hd't
          · exact htno d' (Finset.mem_erase.mpr ⟨hd'ne, hd'D⟩) hd't
      · have hge2 : 2 ≤ (privNbrs G D x).card := by
          have := Finset.card_pos.mpr hEd_ne; omega
        -- Check if some u ∈ E_x has no neighbor in {z, q}
        by_contra hno
        have hall : ∀ u ∈ privNbrs G D x, G.Adj z u ∨ G.Adj q u := by
          intro u hu
          by_contra hu'
          push Not at hu'
          obtain ⟨hxu, huD, huno⟩ := mem_privNbrs_iff.mp hu
          apply hno
          refine ⟨u, (mem_privNbrs_iff_not_dom hDstar_ind
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hxD⟩)))).mpr
            ⟨hxu, ?_⟩⟩
          rintro (hu_m | ⟨d', hd', hd'u⟩)
          · have hm := Finset.mem_of_mem_erase hu_m
            simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hm
            rcases hm with rfl | rfl | ⟨_, huD'⟩
            · exact hzZ (Or.inr ⟨x, hxD, hxu⟩)
            · exact hqno x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) hxu
            · exact huD huD'
          · have hd'ne : d' ≠ x := (Finset.mem_erase.mp hd').1
            have hm := Finset.mem_of_mem_erase hd'
            simp only [Dstar, Finset.mem_insert, Finset.mem_erase] at hm
            rcases hm with rfl | rfl | ⟨_, hd'D⟩
            · exact hu'.1 hd'u
            · exact hu'.2 hd'u
            · exact huno d' (Finset.mem_erase.mpr ⟨hd'ne, hd'D⟩) hd'u
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hge2
        have hxu₁ := (mem_privNbrs_iff.mp hu₁).1
        have hxu₂ := (mem_privNbrs_iff.mp hu₂).1
        have no_same_z : ¬(G.Adj z u₁ ∧ G.Adj z u₂) := fun ⟨h1, h2⟩ =>
          no_cycle4 (hg.trans' (by decide)) h1 hxu₁.symm hxu₂ h2.symm (fun h => hzD (h ▸ hxD)) hu12
        have no_same_q : ¬(G.Adj q u₁ ∧ G.Adj q u₂) := fun ⟨h1, h2⟩ =>
          no_cycle4 (hg.trans' (by decide)) h1 hxu₁.symm hxu₂ h2.symm (fun h => hqD (h ▸ hxD)) hu12
        -- Thus one is adj to q and the other to z, forming a 7-cycle v - q - s - x - t - z - p - v
        have h7 : ∃ s t, s ∈ privNbrs G D x ∧ t ∈ privNbrs G D x ∧ s ≠ t ∧
            G.Adj q s ∧ G.Adj z t := by
          rcases hall u₁ hu₁ with h1z | h1q <;> rcases hall u₂ hu₂ with h2z | h2q
          · exact (no_same_z ⟨h1z, h2z⟩).elim
          · exact ⟨u₂, u₁, hu₂, hu₁, hu12.symm, h2q, h1z⟩
          · exact ⟨u₁, u₂, hu₁, hu₂, hu12, h1q, h2z⟩
          · exact (no_same_q ⟨h1q, h2q⟩).elim
        rcases h7 with ⟨s, t, hs, ht, hst, hqs, hzt⟩
        obtain ⟨hxs, hsD, hsno⟩ := mem_privNbrs_iff.mp hs
        obtain ⟨hxt, htD, htno⟩ := mem_privNbrs_iff.mp ht
        refine no_cycle7 (hg.trans' (by decide)) hvq hqs hxs.symm hxt hzt.symm hpz.symm hvp.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        -- All 7 vertices v, q, s, x, t, z, p are distinct!
        have hne_vq : v ≠ q := hvq.ne
        have hne_vs : v ≠ s := fun h => hsD (h ▸ hv)
        have hne_vx : v ≠ x := hxv.symm
        have hne_vt : v ≠ t := fun h => htD (h ▸ hv)
        have hne_vz : v ≠ z := fun h => hzD (h ▸ hv)
        have hne_vp : v ≠ p := hvp.ne
        have hne_qs : q ≠ s := hqs.ne
        have hne_qx : q ≠ x := fun h => hqD (h ▸ hxD)
        have hne_qt : q ≠ t := fun h => hqno x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) (h ▸ hxt)
        have hne_qz : q ≠ z := hzq.symm
        have hne_sx : s ≠ x := hxs.symm.ne
        have hne_sz : s ≠ z := fun h => hzZ (h ▸ Or.inr ⟨x, hxD, hxs⟩)
        have hne_sp : s ≠ p := fun h => hpno x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) (h ▸ hxs)
        have hne_xt : x ≠ t := hxt.ne
        have hne_xz : x ≠ z := fun h => hzD (h ▸ hxD)
        have hne_xp : x ≠ p := fun h => hpD (h ▸ hxD)
        have hne_tz : t ≠ z := hzt.symm.ne
        have hne_tp : t ≠ p := fun h => hpno x (Finset.mem_erase.mpr ⟨hxv, hxD⟩) (h ▸ hxt)
        have hne_zp : z ≠ p := hpz.symm.ne
        exact ⟨⟨hne_vq, hne_vs, hne_vx, hne_vt, hne_vz, hne_vp⟩,
          ⟨hne_qs, hne_qx, hne_qt, hne_qz, hqp⟩,
          ⟨hne_sx, hst, hne_sz, hne_sp⟩,
          ⟨hne_xt, hne_xz, hne_xp⟩,
          ⟨hne_tz, hne_tp⟩, hne_zp⟩
  -- Contradiction: |Dstar| = |D| + 1
  have hqnot : q ∉ D.erase v := fun h => hqD (Finset.mem_of_mem_erase h)
  have hznot : z ∉ insert q (D.erase v) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hzq, fun h => hzD h.2⟩
  have hcard_star : Dstar.card = D.card + 1 := by
    simp only [Dstar]
    rw [Finset.card_insert_of_notMem hznot, Finset.card_insert_of_notMem hqnot,
      Finset.card_erase_of_mem hv]
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have heq := hwvc D Dstar hDmin hDstar_min
  omega

/-- Step 2b of Proposition 3.4: At girth ≥ 8, `activePriv G D v = ∅` for every `MaxNhdSet G D`
    and every `v ∈ D`. -/
lemma activePriv_eq_empty [DecidableRel G.Adj] (hg : (8 : ℕ∞) ≤ G.egirth)
    (hwvc : IsWellVECovered G) :
    ∀ D : Finset V, MaxNhdSet G D → ∀ v ∈ D, activePriv G D v = ∅ := by
  classical
  by_contra hcon
  push Not at hcon
  let P : Finset (Finset V × V) :=
    (Finset.univ : Finset (Finset V × V)).filter
      (fun x => MaxNhdSet G x.1 ∧ x.2 ∈ x.1 ∧ (activePriv G x.1 x.2).Nonempty)
  have hPne : P.Nonempty := by
    rcases hcon with ⟨D, hmax, v, hv, hne⟩
    exact ⟨(D, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hv, hne⟩⟩
  obtain ⟨⟨D, v⟩, hDvMem, hDvMin⟩ := Finset.exists_min_image P (fun x => (activePriv G x.1 x.2).card) hPne
  obtain ⟨hmax, hv, hAne⟩ := (Finset.mem_filter.mp hDvMem).2
  dsimp only at hmax hv hAne hDvMin
  have hDmin := hmax.1
  have hDind := hDmin.1.1
  have hDve := hDmin.1.2
  set k := (activePriv G D v).card
  have hk_ne1 : k ≠ 1 := activePriv_card_ne_one hg hwvc D hmax v hv
  have hk_ge2 : 2 ≤ k := by have := Finset.card_pos.mpr hAne; omega
  -- Pick p₁ ∈ A_v and a witness z(p) ∈ Z adjacent to p for each p ∈ A_v.erase p₁
  obtain ⟨p₁, hp₁A⟩ := hAne
  have hp₁_priv : p₁ ∈ privNbrs G D v := activePriv_subset_privNbrs D v hp₁A
  obtain ⟨hvp₁, hp₁D, hp₁no⟩ := mem_privNbrs_iff.mp hp₁_priv
  have hchoose : ∀ p : V, ∃ z : V, p ∈ activePriv G D v → ¬IsDominatedBy G D z ∧ G.Adj p z := by
    intro p
    by_cases hp : p ∈ activePriv G D v
    · obtain ⟨_, z, hz, hpz⟩ := mem_activePriv_iff.mp hp
      exact ⟨z, fun _ => ⟨hz, hpz⟩⟩
    · exact ⟨v, fun h => (hp h).elim⟩
  choose zf hzf using hchoose
  let rest : Finset V := (activePriv G D v).erase p₁
  let Zimg : Finset V := rest.image zf
  let X : Finset V := insert p₁ Zimg
  let Dstar : Finset V := (D.erase v) ∪ X
  -- zf is injective on rest (otherwise 4-cycle through v)
  have hzf_inj : Set.InjOn zf rest := by
    intro a ha b hb hab
    by_contra hne
    have haA := Finset.mem_of_mem_erase ha
    have hbA := Finset.mem_of_mem_erase hb
    have hva := (mem_privNbrs_iff.mp (activePriv_subset_privNbrs D v haA)).1
    have hvb := (mem_privNbrs_iff.mp (activePriv_subset_privNbrs D v hbA)).1
    have haz := (hzf a haA).2
    have hbz := (hzf b hbA).2
    have hvz : v ≠ zf a := fun h => (hzf a haA).1 (h ▸ Or.inl hv)
    exact no_cycle4 (hg.trans' (by decide)) hva haz (hab ▸ hbz).symm hvb.symm hvz hne
  -- No p ∈ A_v is adjacent to zf p' for p' ≠ p (4-cycle through v)
  have hno_cross : ∀ a ∈ activePriv G D v, ∀ b ∈ activePriv G D v, a ≠ b → ¬G.Adj a (zf b) := by
    intro a ha b hb hab hadj
    have hva := (mem_privNbrs_iff.mp (activePriv_subset_privNbrs D v ha)).1
    have hvb := (mem_privNbrs_iff.mp (activePriv_subset_privNbrs D v hb)).1
    have hbz := (hzf b hb).2
    have hvz : v ≠ zf b := fun h => (hzf b hb).1 (h ▸ Or.inl hv)
    exact no_cycle4 (hg.trans' (by decide)) hva hadj hbz.symm hvb.symm hvz hab
  -- All elements of Zimg are undominated by D
  have hZimg_Z : ∀ w ∈ Zimg, ¬IsDominatedBy G D w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
    exact (hzf p (Finset.mem_of_mem_erase hp)).1
  -- X is independent and disjoint from D.erase v
  have hp₁_not_Zimg : p₁ ∉ Zimg := fun h => hZimg_Z p₁ h (Or.inr ⟨v, hv, hvp₁⟩)
  have hdisj_DX : Disjoint (D.erase v) X := by
    rw [Finset.disjoint_left]
    intro x hx hxX
    have hxD := Finset.mem_of_mem_erase hx
    rcases Finset.mem_insert.mp hxX with rfl | hxZ
    · exact hp₁D hxD
    · exact hZimg_Z x hxZ (Or.inl hxD)
  have hDstar_ind : IsIndep G Dstar := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haD | haX <;> rcases Finset.mem_union.mp hb with hbD | hbX
    · exact hDind a (Finset.mem_of_mem_erase haD) b (Finset.mem_of_mem_erase hbD) hab
    · rcases Finset.mem_insert.mp hbX with rfl | hbZ
      · exact hp₁no a haD hab
      · exact hZimg_Z b hbZ (Or.inr ⟨a, Finset.mem_of_mem_erase haD, hab⟩)
    · rcases Finset.mem_insert.mp haX with rfl | haZ
      · exact hp₁no b hbD hab.symm
      · exact hZimg_Z a haZ (Or.inr ⟨b, Finset.mem_of_mem_erase hbD, hab.symm⟩)
    · rcases Finset.mem_insert.mp haX with hap1 | haZ <;>
        rcases Finset.mem_insert.mp hbX with hbp1 | hbZ
      · subst a; subst b; exact G.ne_of_adj hab rfl
      · subst a; rcases Finset.mem_image.mp hbZ with ⟨p, hp, rfl⟩
        exact hno_cross p₁ hp₁A p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1.symm hab
      · subst b; rcases Finset.mem_image.mp haZ with ⟨p, hp, rfl⟩
        exact hno_cross p₁ hp₁A p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1.symm hab.symm
      · exact (isVEDominating_iff_indep_undom.mp hDve) a b (hZimg_Z a haZ) (hZimg_Z b hbZ) hab
  -- Dstar is ve-dominating: newly undominated vertices lie in E_v \ A_v, which is independent and
  -- has no edge to Z
  have hDstar_ve : IsVEDominating G Dstar := by
    rw [isVEDominating_iff_indep_undom]
    intro a b ha hb hab
    have hclassify : ∀ w, ¬IsDominatedBy G Dstar w →
        ¬IsDominatedBy G D w ∨ (w ∈ privNbrs G D v ∧ w ∉ activePriv G D v) := by
      intro w hw
      by_cases hwD : IsDominatedBy G D w
      · right
        have hwv : w ≠ v := fun h => hw (Or.inr ⟨p₁, Finset.mem_union_right _ (Finset.mem_insert_self _ _), h ▸ hvp₁.symm⟩)
        have hnd : ¬IsDominatedBy G (D.erase v) w := fun h =>
          hw (isDominatedBy_mono Finset.subset_union_left h)
        have hw_priv : w ∈ privNbrs G D v := by
          rcases hwD with hw_in | ⟨d, hdD, hdw⟩
          · exact (hnd (Or.inl (Finset.mem_erase.mpr ⟨hwv, hw_in⟩))).elim
          · have hdv : d = v := by
              by_contra hne
              exact hnd (Or.inr ⟨d, Finset.mem_erase.mpr ⟨hne, hdD⟩, hdw⟩)
            subst hdv
            exact (mem_privNbrs_iff_not_dom hDind hv).mpr ⟨hdw, hnd⟩
        refine ⟨hw_priv, fun hwA => ?_⟩
        by_cases hwp₁ : w = p₁
        · exact hw (Or.inl (Finset.mem_union_right _ (hwp₁ ▸ Finset.mem_insert_self _ _)))
        · have hwrest : w ∈ rest := Finset.mem_erase.mpr ⟨hwp₁, hwA⟩
          exact hw (Or.inr ⟨zf w, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem zf hwrest)), (hzf w hwA).2.symm⟩)
      · exact Or.inl hwD
    rcases hclassify a ha with haZ | ⟨haE, haNotA⟩
    · rcases hclassify b hb with hbZ | ⟨hbE, hbNotA⟩
      · exact (isVEDominating_iff_indep_undom.mp hDve) a b haZ hbZ hab
      · exact hbNotA (mem_activePriv_iff.mpr ⟨hbE, a, haZ, hab.symm⟩)
    · rcases hclassify b hb with hbZ | ⟨hbE, hbNotA⟩
      · exact haNotA (mem_activePriv_iff.mpr ⟨haE, b, hbZ, hab⟩)
      · exact no_cycle3 (hg.trans' (by decide)) (mem_privNbrs_iff.mp haE).1 hab (mem_privNbrs_iff.mp hbE).1.symm
  -- Show Dstar is minimal!
  have hDstar_min : IsMinIndepVEDom G Dstar := by
    rw [isMinIndepVEDom_iff_privNbrs ⟨hDstar_ind, hDstar_ve⟩]
    intro x hx
    rcases Finset.mem_union.mp hx with hxD | hxX
    · -- x = d ∈ D.erase v
      have hdv : x ≠ v := (Finset.mem_erase.mp hxD).1
      have hdD : x ∈ D := Finset.mem_of_mem_erase hxD
      have hEd_ne : (privNbrs G D x).Nonempty :=
        (isMinIndepVEDom_iff_privNbrs hDmin.1).mp hDmin x hdD
      by_contra hno
      -- Then every u ∈ E_x must have a neighbor in X!
      have hall : ∀ u ∈ privNbrs G D x, ∃ y ∈ X, G.Adj y u := by
        intro u hu
        by_contra hu'
        push Not at hu'
        obtain ⟨hxu, huD, huno⟩ := mem_privNbrs_iff.mp hu
        apply hno
        refine ⟨u, (mem_privNbrs_iff_not_dom hDstar_ind hx).mpr ⟨hxu, ?_⟩⟩
        rintro (hu_in | ⟨d', hd', hd'u⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hu_in) with hu_er | huX
          · exact huD (Finset.mem_of_mem_erase hu_er)
          · rcases Finset.mem_insert.mp huX with rfl | huZ
            · exact hp₁no x (Finset.mem_erase.mpr ⟨hdv, hdD⟩) hxu
            · exact hZimg_Z u huZ (Or.inr ⟨x, hdD, hxu⟩)
        · have hd'ne : d' ≠ x := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'X
          · exact huno d' (Finset.mem_erase.mpr ⟨hd'ne, Finset.mem_of_mem_erase hd'er⟩) hd'u
          · exact hu' d' hd'X hd'u
      -- Case 1: |E_x| = 1, say E_x = {t}
      by_cases h1 : (privNbrs G D x).card = 1
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
        have ht_in : t ∈ privNbrs G D x := ht ▸ Finset.mem_singleton_self t
        obtain ⟨y, hyX, hyt⟩ := hall t ht_in
        have hnoZ_t := (singleton_priv_swap hwvc hmax hdD ht).2.2.1
        have hy_p1 : y = p₁ := by
          rcases Finset.mem_insert.mp hyX with rfl | hyZ
          · rfl
          · exact (hnoZ_t y (hZimg_Z y hyZ) hyt.symm).elim
        subst y
        obtain ⟨hmax', hv', _, hact'⟩ :=
          singleton_swap_shrinks_priv (hg.trans' (by decide)) hwvc hmax hv hdD hdv ht hp₁_priv hyt
        have hA'_card : (activePriv G (insert t (D.erase x)) v).card = k - 1 := by
          rw [hact', Finset.card_erase_of_mem hp₁A]
        have hA'_ne : (activePriv G (insert t (D.erase x)) v).Nonempty := by
          rw [← Finset.card_pos]; omega
        have hmemP : (insert t (D.erase x), v) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax', hv', hA'_ne⟩
        have hle := hDvMin (insert t (D.erase x), v) hmemP
        dsimp only at hle
        omega
      · -- Case 2: |E_x| ≥ 2
        have hge2 : 2 ≤ (privNbrs G D x).card := by have := Finset.card_pos.mpr hEd_ne; omega
        -- No y ∈ X can have two neighbors in E_x (4-cycle through x)
        have huniq_y : ∀ y ∈ X, ∀ u₁ ∈ privNbrs G D x, ∀ u₂ ∈ privNbrs G D x,
            G.Adj y u₁ → G.Adj y u₂ → u₁ = u₂ := by
          intro y hy u₁ hu₁ u₂ hu₂ h1 h2
          by_contra hne
          have hxu₁ := (mem_privNbrs_iff.mp hu₁).1
          have hxu₂ := (mem_privNbrs_iff.mp hu₂).1
          have hyx : y ≠ x := by
            rintro rfl
            exact Finset.disjoint_left.mp hdisj_DX hxD hy
          exact no_cycle4 (hg.trans' (by decide)) h1 hxu₁.symm hxu₂ h2.symm hyx hne
        -- p₁ has NO neighbor in E_x (otherwise the other vertex in E_x hits some zf p_i -> 7-cycle!)
        have hp₁_none : ∀ s ∈ privNbrs G D x, ¬G.Adj p₁ s := by
          intro s hs hp1s
          have hex_t : ((privNbrs G D x).erase s).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hs]; omega
          obtain ⟨t, hter⟩ := hex_t
          have hts : t ≠ s := (Finset.mem_erase.mp hter).1
          have ht : t ∈ privNbrs G D x := (Finset.mem_erase.mp hter).2
          obtain ⟨y, hyX, hyt⟩ := hall t ht
          rcases Finset.mem_insert.mp hyX with hyp1 | hyZ
          · subst y; exact hts (huniq_y p₁ (Finset.mem_insert_self _ _) t ht s hs hyt hp1s)
          · rcases Finset.mem_image.mp hyZ with ⟨pi, hpi, rfl⟩
            have hpi_ne : pi ≠ p₁ := (Finset.mem_erase.mp hpi).1
            have hpiA : pi ∈ activePriv G D v := Finset.mem_of_mem_erase hpi
            have hpi_priv := activePriv_subset_privNbrs D v hpiA
            obtain ⟨hvpi, hpiD, hpino⟩ := mem_privNbrs_iff.mp hpi_priv
            obtain ⟨hzpiZ, hpiz⟩ := hzf pi hpiA
            obtain ⟨hxs, hsD, hsno⟩ := mem_privNbrs_iff.mp hs
            obtain ⟨hxt, htD, htno⟩ := mem_privNbrs_iff.mp ht
            -- 7-cycle v - p₁ - s - x - t - zf pi - pi - v
            refine no_cycle7 (hg.trans' (by decide)) hvp₁ hp1s hxs.symm hxt hyt.symm hpiz.symm hvpi.symm ?_
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            have hzD : zf pi ∉ D := fun h => hzpiZ (Or.inl h)
            refine ⟨⟨hvp₁.ne, fun h => hsD (h ▸ hv), hdv.symm, fun h => htD (h ▸ hv),
                fun h => hzD (h ▸ hv), hvpi.ne⟩,
              ⟨hp1s.ne, fun h => hp₁D (h ▸ hdD),
                fun h => hp₁no x (Finset.mem_erase.mpr ⟨hdv, hdD⟩) (h ▸ hxt),
                fun h => hzpiZ (h ▸ Or.inr ⟨v, hv, hvp₁⟩), hpi_ne.symm⟩,
              ⟨hxs.symm.ne, hts.symm, fun h => hzpiZ (h ▸ Or.inr ⟨x, hdD, hxs⟩),
                fun h => hpino x (Finset.mem_erase.mpr ⟨hdv, hdD⟩) (h ▸ hxs)⟩,
              ⟨hxt.ne, fun h => hzD (h ▸ hdD), fun h => hpiD (h ▸ hdD)⟩,
              ⟨hyt.symm.ne, fun h => hpino x (Finset.mem_erase.mpr ⟨hdv, hdD⟩) (h ▸ hxt)⟩,
              hpiz.symm.ne⟩
        -- Hence every u ∈ E_x has a neighbor in Zimg, so E_x = A_x and |E_x| ≤ |Zimg| = k - 1!
        have hEx_sub : privNbrs G D x ⊆ activePriv G D x := by
          intro u hu
          obtain ⟨y, hyX, hyu⟩ := hall u hu
          rcases Finset.mem_insert.mp hyX with rfl | hyZ
          · exact (hp₁_none u hu hyu).elim
          · exact mem_activePriv_iff.mpr ⟨hu, y, hZimg_Z y hyZ, hyu.symm⟩
        have hAx_eq : activePriv G D x = privNbrs G D x :=
          Finset.Subset.antisymm (activePriv_subset_privNbrs D x) hEx_sub
        -- Map each u ∈ E_x to its neighbor in Zimg; this map is injective by huniq_y!
        have hmap : ∀ u : V, ∃ y : V, u ∈ privNbrs G D x → y ∈ Zimg ∧ G.Adj y u := by
          intro u
          by_cases hu : u ∈ privNbrs G D x
          · obtain ⟨y, hyX, hyu⟩ := hall u hu
            rcases Finset.mem_insert.mp hyX with rfl | hyZ
            · exact (hp₁_none u hu hyu).elim
            · exact ⟨y, fun _ => ⟨hyZ, hyu⟩⟩
          · exact ⟨v, fun h => (hu h).elim⟩
        choose yf hyf using hmap
        have hyf_inj : Set.InjOn yf (privNbrs G D x) := by
          intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨hy₁, hadj₁⟩ := hyf u₁ hu₁
          obtain ⟨_, hadj₂⟩ := hyf u₂ hu₂
          exact huniq_y (yf u₁) (Finset.mem_insert_of_mem hy₁) u₁ hu₁ u₂ hu₂ hadj₁ (heq ▸ hadj₂)
        have hcard_le : (privNbrs G D x).card ≤ Zimg.card := by
          calc (privNbrs G D x).card = ((privNbrs G D x).image yf).card :=
                (Finset.card_image_of_injOn hyf_inj).symm
            _ ≤ Zimg.card := Finset.card_le_card (by
                intro w hw
                rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
                exact (hyf u hu).1)
        have hZimg_card : Zimg.card = k - 1 := by
          rw [Finset.card_image_of_injOn hzf_inj, Finset.card_erase_of_mem hp₁A]
        have hAx_ne : (activePriv G D x).Nonempty := hAx_eq ▸ hEd_ne
        have hmemP : (D, x) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hdD, hAx_ne⟩
        have hmin_k := hDvMin (D, x) hmemP
        rw [hAx_eq] at hmin_k
        omega
    · -- x ∈ X: either x = p₁ (private neighbor v) or x = zf p (private neighbor p)
      rcases Finset.mem_insert.mp hxX with hxp1 | hxZ
      · subst x
        refine ⟨v, (mem_privNbrs_iff_not_dom hDstar_ind hx).mpr ⟨hvp₁.symm, ?_⟩⟩
        rintro (hv_in | ⟨d', hd', hd'v⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hv_in) with hv_er | hvX
          · exact (Finset.mem_erase.mp hv_er).1 rfl
          · rcases Finset.mem_insert.mp hvX with hvp1' | hvZ
            · exact (Finset.mem_erase.mp hv_in).1 hvp1'
            · exact hZimg_Z v hvZ (Or.inl hv)
        · have hd'ne : d' ≠ p₁ := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'X
          · exact hDind d' (Finset.mem_of_mem_erase hd'er) v hv hd'v
          · rcases Finset.mem_insert.mp hd'X with hd'p1 | hd'Z
            · exact hd'ne hd'p1
            · exact hZimg_Z d' hd'Z (Or.inr ⟨v, hv, hd'v.symm⟩)
      · rcases Finset.mem_image.mp hxZ with ⟨p, hp, rfl⟩
        have hpA : p ∈ activePriv G D v := Finset.mem_of_mem_erase hp
        have hp_ne : p ≠ p₁ := (Finset.mem_erase.mp hp).1
        obtain ⟨hzZ, hpz⟩ := hzf p hpA
        obtain ⟨hvp, hpD, hpno⟩ := mem_privNbrs_iff.mp (activePriv_subset_privNbrs D v hpA)
        refine ⟨p, (mem_privNbrs_iff_not_dom hDstar_ind hx).mpr ⟨hpz.symm, ?_⟩⟩
        rintro (hp_in | ⟨d', hd', hd'p⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hp_in) with hp_er | hpX
          · exact hpD (Finset.mem_of_mem_erase hp_er)
          · rcases Finset.mem_insert.mp hpX with hpp1 | hpZ
            · exact hp_ne hpp1
            · exact hZimg_Z p hpZ (Or.inr ⟨v, hv, hvp⟩)
        · have hd'ne : d' ≠ zf p := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'X
          · exact hpno d' hd'er hd'p
          · rcases Finset.mem_insert.mp hd'X with hd'p1 | hd'Z
            · subst d'; exact no_cycle3 (hg.trans' (by decide)) hvp₁ hd'p hvp.symm
            · rcases Finset.mem_image.mp hd'Z with ⟨p', hp', rfl⟩
              have hpp' : p ≠ p' := fun h => hd'ne (h ▸ rfl)
              exact hno_cross p hpA p' (Finset.mem_of_mem_erase hp') hpp' hd'p.symm
  -- Contradiction: |Dstar| = |D| - 1 + k > |D|
  have hcard_star : Dstar.card = D.card + k - 1 := by
    rw [Finset.card_union_of_disjoint hdisj_DX, Finset.card_erase_of_mem hv,
      Finset.card_insert_of_notMem hp₁_not_Zimg, Finset.card_image_of_injOn hzf_inj,
      Finset.card_erase_of_mem hp₁A]
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have heq := hwvc D Dstar hDmin hDstar_min
  omega

/-- Step 3 of Proposition 3.4 + Corollary 3.6: Every well-ve-covered graph without isolated
    vertices and with girth ≥ 8 admits an efficient dominating set. -/
theorem exists_efficient_dom [DecidableRel G.Adj] (hg : (8 : ℕ∞) ≤ G.egirth)
    (hnoiso : ∀ v : V, 1 ≤ G.degree v) (hwvc : IsWellVECovered G) :
    ∃ D : Finset V, IsEfficientDom G D := by
  classical
  obtain ⟨D, hmax⟩ := exists_maxNhdSet G
  have hDmin := hmax.1
  have hDind := hDmin.1.1
  have hDve := hDmin.1.2
  have hAempty := activePriv_eq_empty hg hwvc D hmax
  -- Prove D is dominating
  have hdom : IsDominating G D := by
    intro z
    by_contra hzZ
    have hpos : 0 < (G.neighborFinset z).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hnoiso z
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    rw [SimpleGraph.mem_neighborFinset] at hq
    have hq_dom : IsDominatedBy G D q := by
      by_contra hqZ
      exact (isVEDominating_iff_indep_undom.mp hDve) z q hzZ hqZ hq
    have hqD : q ∉ D := fun h => hzZ (Or.inr ⟨q, h, hq.symm⟩)
    let U : Finset V := D.filter (fun d => G.Adj d q)
    have hUsub : U ⊆ D := Finset.filter_subset _ _
    have hUne : U.Nonempty := by
      rcases hq_dom with h | ⟨d, hd, hdq⟩
      · exact (hqD h).elim
      · exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdq⟩⟩
    have hUge2 : 2 ≤ U.card := by
      by_contra hlt
      have h1 : U.card = 1 := by have := Finset.card_pos.mpr hUne; omega
      obtain ⟨v, hvU⟩ := Finset.card_eq_one.mp h1
      have hv_in : v ∈ U := hvU ▸ Finset.mem_singleton_self v
      have hvD : v ∈ D := (Finset.mem_filter.mp hv_in).1
      have hvq : G.Adj v q := (Finset.mem_filter.mp hv_in).2
      have hq_priv : q ∈ privNbrs G D v := by
        refine mem_privNbrs_iff.mpr ⟨hvq, hqD, fun d' hd' hd'q => ?_⟩
        have hd'U : d' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hd', hd'q⟩
        rw [hvU, Finset.mem_singleton] at hd'U
        exact (Finset.mem_erase.mp hd').1 hd'U
      have hqA : q ∈ activePriv G D v := mem_activePriv_iff.mpr ⟨hq_priv, z, hzZ, hq.symm⟩
      rw [hAempty v hvD] at hqA
      exact Finset.notMem_empty q hqA
    -- Form D'' = insert q (D \ U) of size < |D|
    let D'' : Finset V := insert q (D \ U)
    have hqnot : q ∉ D \ U := fun h => hqD (Finset.mem_sdiff.mp h).1
    have hD''card : D''.card < D.card := by
      have hUle : U.card ≤ D.card := Finset.card_le_card hUsub
      rw [Finset.card_insert_of_notMem hqnot, Finset.card_sdiff_of_subset hUsub]
      omega
    have hD''ind : IsIndep G D'' := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.ne_of_adj hab rfl
      · exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb').1, hab.symm⟩)
      · exact (Finset.mem_sdiff.mp ha').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha').1, hab⟩)
      · exact hDind a (Finset.mem_sdiff.mp ha').1 b (Finset.mem_sdiff.mp hb').1 hab
    have hD''ve : IsVEDominating G D'' := by
      rw [isVEDominating_iff_indep_undom]
      intro a b ha hb hab
      have hclass : ∀ w, ¬IsDominatedBy G D'' w →
          ¬IsDominatedBy G D w ∨ ∃ d ∈ U, w ∈ privNbrs G D d := by
        intro w hw
        by_cases hwD : IsDominatedBy G D w
        · right
          have hwq : w ≠ q := fun h => hw (Or.inl (h ▸ Finset.mem_insert_self _ _))
          have hnd : ¬IsDominatedBy G (D \ U) w := fun h =>
            hw (isDominatedBy_mono (Finset.subset_insert _ _) h)
          rcases hwD with hw_in | ⟨d, hdD, hdw⟩
          · by_cases hwU : w ∈ U
            · exact (hw (Or.inr ⟨q, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hwU).2.symm⟩)).elim
            · exact (hnd (Or.inl (Finset.mem_sdiff.mpr ⟨hw_in, hwU⟩))).elim
          · by_cases hdU : d ∈ U
            · refine ⟨d, hdU, mem_privNbrs_iff.mpr ⟨hdw, fun hw_in => hDind d hdD w hw_in hdw, ?_⟩⟩
              intro d' hd' hd'w
              have hd'ne : d' ≠ d := (Finset.mem_erase.mp hd').1
              have hd'D : d' ∈ D := Finset.mem_of_mem_erase hd'
              by_cases hd'U : d' ∈ U
              · -- 4-cycle d - q - d' - w - d
                have hdq := (Finset.mem_filter.mp hdU).2
                have hd'q := (Finset.mem_filter.mp hd'U).2
                exact no_cycle4 (hg.trans' (by decide)) hdq hd'q.symm hd'w hdw.symm hd'ne.symm hwq.symm
              · exact hnd (Or.inr ⟨d', Finset.mem_sdiff.mpr ⟨hd'D, hd'U⟩, hd'w⟩)
            · exact (hnd (Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hdD, hdU⟩, hdw⟩)).elim
        · exact Or.inl hwD
      rcases hclass a ha with haZ | ⟨da, hdaU, haE⟩
      · rcases hclass b hb with hbZ | ⟨db, hdbU, hbE⟩
        · exact (isVEDominating_iff_indep_undom.mp hDve) a b haZ hbZ hab
        · have hbA : b ∈ activePriv G D db := mem_activePriv_iff.mpr ⟨hbE, a, haZ, hab.symm⟩
          rw [hAempty db (Finset.mem_filter.mp hdbU).1] at hbA
          exact Finset.notMem_empty b hbA
      · rcases hclass b hb with hbZ | ⟨db, hdbU, hbE⟩
        · have haA : a ∈ activePriv G D da := mem_activePriv_iff.mpr ⟨haE, b, hbZ, hab⟩
          rw [hAempty da (Finset.mem_filter.mp hdaU).1] at haA
          exact Finset.notMem_empty a haA
        · have hdaa := (mem_privNbrs_iff.mp haE).1
          have hdbb := (mem_privNbrs_iff.mp hbE).1
          by_cases hdeq : da = db
          · subst hdeq; exact no_cycle3 (hg.trans' (by decide)) hdaa hab hdbb.symm
          · -- 5-cycle da - a - b - db - q - da
            have hdaq := (Finset.mem_filter.mp hdaU).2
            have hdbq := (Finset.mem_filter.mp hdbU).2
            have haq : a ≠ q := fun h => ha (Or.inl (h ▸ Finset.mem_insert_self _ _))
            have hbq : b ≠ q := fun h => hb (Or.inl (h ▸ Finset.mem_insert_self _ _))
            have hadb : a ≠ db := fun h => (mem_privNbrs_iff.mp haE).2.1 (h ▸ (Finset.mem_filter.mp hdbU).1)
            have hbda : b ≠ da := fun h => (mem_privNbrs_iff.mp hbE).2.1 (h ▸ (Finset.mem_filter.mp hdaU).1)
            exact no_cycle5 (hg.trans' (by decide)) hdaa hab hdbb.symm hdbq hdaq.symm
              hbda.symm hdeq hadb haq hbq
    have hle := card_le_of_isIndepVEDom hwvc hDmin ⟨hD''ind, hD''ve⟩
    omega
  exact ⟨D, indep_dom_isEfficientDom (hg.trans' (by decide)) hwvc hDmin hDind hdom rfl⟩

end DominationBridge

section LowCenter

variable {G : SimpleGraph V}

omit [DecidableEq V] in
/-- Lemma 3.8: Every efficient dominating set of a nonempty well-ve-covered graph with
    `δ(G) ≥ 2` and girth ≥ 8 contains a vertex of degree 2. -/
theorem exists_deg_two_center [DecidableRel G.Adj] (hg : (8 : ℕ∞) ≤ G.egirth)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hwvc : IsWellVECovered G)
    {D : Finset V} (heff : IsEfficientDom G D) (hDne : D.Nonempty) :
    ∃ r ∈ D, G.degree r = 2 := by
  classical
  by_contra hno
  push Not at hno
  have hge3 : ∀ h ∈ D, 3 ≤ G.degree h := fun h hh => by
    have := hdeg h; have := hno h hh; omega
  have hDmin : IsMinIndepVEDom G D :=
    isEfficientDom_isMinIndepVEDom heff (fun v => by have := hdeg v; omega)
  obtain ⟨d, hdD⟩ := hDne
  -- Pick distinct a, b ∈ C_d
  have hCd_ge3 : 3 ≤ (G.neighborFinset d).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hge3 d hdD
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset d).card)
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  -- Pick x ∈ N(a) \ {d}, y ∈ N(b) \ {d}
  have hxa_ex : ((G.neighborFinset a).erase d).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr ha.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg a; omega
  obtain ⟨x, hx_er⟩ := hxa_ex
  have hxd : x ≠ d := (Finset.mem_erase.mp hx_er).1
  have hax : G.Adj a x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hx_er).2
  have hyb_ex : ((G.neighborFinset b).erase d).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hb.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg b; omega
  obtain ⟨y, hy_er⟩ := hyb_ex
  have hyd : y ≠ d := (Finset.mem_erase.mp hy_er).1
  have hby : G.Adj b y := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hy_er).2
  -- Unique centers e, f ∈ D of x, y
  have hxD : x ∉ D := fun h => by
    have haD : a ∉ D := fun h' => heff.1 d hdD a h' ha
    have heq := heff.2.2 a haD d hdD x h ha hax.symm
    exact hxd heq.symm
  have hyD : y ∉ D := fun h => by
    have hbD : b ∉ D := fun h' => heff.1 d hdD b h' hb
    have heq := heff.2.2 b hbD d hdD y h hb hby.symm
    exact hyd heq.symm
  obtain ⟨e, heD, hex_or, _⟩ := efficientDom_exists_center heff x
  have hex : G.Adj e x := hex_or.resolve_left (fun h => hxD (h ▸ heD))
  obtain ⟨f, hfD, hfy_or, _⟩ := efficientDom_exists_center heff y
  have hfy : G.Adj f y := hfy_or.resolve_left (fun h => hyD (h ▸ hfD))
  have hed : e ≠ d := fun h => efficientDom_block_indep (hg.trans' (by decide)) heff ha (h ▸ hex) hax
  have hfd : f ≠ d := fun h => efficientDom_block_indep (hg.trans' (by decide)) heff hb (h ▸ hfy) hby
  have hef : e ≠ f := fun h => by
    subst h
    have h1 := (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD hed.symm
      ha hb hex hfy hax hby).1
    exact hab h1
  -- Choose z ∈ C_e \ {x} and w ∈ C_f \ {y} with ¬G.Adj z w and covering any C_e--C_f edge
  have hzw_ex : ∃ z w, G.Adj e z ∧ z ≠ x ∧ G.Adj f w ∧ w ≠ y ∧ ¬G.Adj z w ∧
      (∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = z ∨ v = w) := by
    by_cases hedge : ∃ z₀ w₀, G.Adj e z₀ ∧ G.Adj f w₀ ∧ G.Adj z₀ w₀
    · rcases hedge with ⟨z₀, w₀, hez₀, hfw₀, hz₀w₀⟩
      have hz₀x : z₀ ≠ x := by
        intro hz₀x; subst z₀
        refine no_cycle7 (hg.trans' (by decide)) ha hax hz₀w₀ hfw₀.symm hfy hby.symm hb.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        have hd_e : ∀ u v, (u = d ∨ G.Adj d u) → (v = e ∨ G.Adj e v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD heD hed.symm hu hv
        have hd_f : ∀ u v, (u = d ∨ G.Adj d u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD hfD hfd.symm hu hv
        have he_f : ∀ u v, (u = e ∨ G.Adj e u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff heD hfD hef hu hv
        have hw₀y : w₀ ≠ y := fun h => no_cycle5 (hg.trans' (by decide)) ha hax (h ▸ hz₀w₀) hby.symm hb.symm
          (hd_e d x (Or.inl rfl) (Or.inr hex)) (hd_f d y (Or.inl rfl) (Or.inr hfy))
          (hd_f a y (Or.inr ha) (Or.inr hfy)) hab (hd_e b x (Or.inr hb) (Or.inr hex)).symm
        exact ⟨⟨ha.ne, hd_e d x (Or.inl rfl) (Or.inr hex), hd_f d w₀ (Or.inl rfl) (Or.inr hfw₀),
            hfd.symm, hd_f d y (Or.inl rfl) (Or.inr hfy), hb.ne⟩,
          ⟨hd_e a x (Or.inr ha) (Or.inr hex), hd_f a w₀ (Or.inr ha) (Or.inr hfw₀),
            hd_f a f (Or.inr ha) (Or.inl rfl), hd_f a y (Or.inr ha) (Or.inr hfy), hab⟩,
          ⟨he_f x w₀ (Or.inr hex) (Or.inr hfw₀), he_f x f (Or.inr hex) (Or.inl rfl),
            he_f x y (Or.inr hex) (Or.inr hfy), (hd_e b x (Or.inr hb) (Or.inr hex)).symm⟩,
          ⟨hfw₀.symm.ne, hw₀y, (hd_f b w₀ (Or.inr hb) (Or.inr hfw₀)).symm⟩,
          ⟨hfy.ne, (hd_f b f (Or.inr hb) (Or.inl rfl)).symm⟩, (hd_f b y (Or.inr hb) (Or.inr hfy)).symm⟩
      have hw₀y : w₀ ≠ y := by
        intro hw₀y; subst w₀
        refine no_cycle7 (hg.trans' (by decide)) ha hax hex.symm hez₀ hz₀w₀ hby.symm hb.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        have hd_e : ∀ u v, (u = d ∨ G.Adj d u) → (v = e ∨ G.Adj e v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD heD hed.symm hu hv
        have hd_f : ∀ u v, (u = d ∨ G.Adj d u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD hfD hfd.symm hu hv
        have he_f : ∀ u v, (u = e ∨ G.Adj e u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff heD hfD hef hu hv
        exact ⟨⟨ha.ne, hd_e d x (Or.inl rfl) (Or.inr hex), hed.symm,
            hd_e d z₀ (Or.inl rfl) (Or.inr hez₀), hd_f d y (Or.inl rfl) (Or.inr hfy), hb.ne⟩,
          ⟨hd_e a x (Or.inr ha) (Or.inr hex), hd_e a e (Or.inr ha) (Or.inl rfl),
            hd_e a z₀ (Or.inr ha) (Or.inr hez₀), hd_f a y (Or.inr ha) (Or.inr hfy), hab⟩,
          ⟨hex.symm.ne, hz₀x.symm, he_f x y (Or.inr hex) (Or.inr hfy),
            (hd_e b x (Or.inr hb) (Or.inr hex)).symm⟩,
          ⟨hez₀.ne, he_f e y (Or.inl rfl) (Or.inr hfy), (hd_e b e (Or.inr hb) (Or.inl rfl)).symm⟩,
          ⟨he_f z₀ y (Or.inr hez₀) (Or.inr hfy), (hd_e b z₀ (Or.inr hb) (Or.inr hez₀)).symm⟩,
          (hd_f b y (Or.inr hb) (Or.inr hfy)).symm⟩
      -- Pick w ∈ C_f \ {y, w₀} (possible since |C_f| ≥ 3)
      have hCf_rem : (((G.neighborFinset f).erase y).erase w₀).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : 3 ≤ (G.neighborFinset f).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hge3 f hfD
        have h2 : w₀ ∈ (G.neighborFinset f).erase y :=
          Finset.mem_erase.mpr ⟨hw₀y, (SimpleGraph.mem_neighborFinset G _ _).mpr hfw₀⟩
        rw [Finset.card_erase_of_mem h2,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy)]
        omega
      obtain ⟨w, hw_mem⟩ := hCf_rem
      have hww₀ : w ≠ w₀ := (Finset.mem_erase.mp hw_mem).1
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
      have hfw : G.Adj f w :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
      refine ⟨z₀, w, hez₀, hz₀x, hfw, hwy, ?_, fun u v heu hfv huv => Or.inl
        (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff heD hfD hef
          heu hez₀ hfv hfw₀ huv hz₀w₀).1⟩
      intro hz₀w
      exact hww₀ (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff heD hfD hef
        hez₀ hez₀ hfw hfw₀ hz₀w hz₀w₀).2
    · push Not at hedge
      have hz_ex : ((G.neighborFinset e).erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hex),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hge3 e heD; omega
      have hw_ex : ((G.neighborFinset f).erase y).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hfy),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hge3 f hfD; omega
      obtain ⟨z, hz⟩ := hz_ex
      obtain ⟨w, hw⟩ := hw_ex
      exact ⟨z, w, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz).2,
        (Finset.mem_erase.mp hz).1,
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2,
        (Finset.mem_erase.mp hw).1,
        hedge z w ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hz).2)
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2),
        fun u v heu hfv huv => (hedge u v heu hfv huv).elim⟩
  rcases hzw_ex with ⟨z, w, hez, hzx, hfw, hwy, hzw_not, hcov_ef⟩
  -- Build S = (D \ {d, e, f}) ∪ {a, b, z, w} of size |D| + 1
  let U : Finset V := {d, e, f}
  let T : Finset V := {a, b, z, w}
  let S : Finset V := (D \ U) ∪ T
  have hd_e : ∀ u v, (u = d ∨ G.Adj d u) → (v = e ∨ G.Adj e v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD heD hed.symm hu hv
  have hd_f : ∀ u v, (u = d ∨ G.Adj d u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff hdD hfD hfd.symm hu hv
  have he_f : ∀ u v, (u = e ∨ G.Adj e u) → (v = f ∨ G.Adj f v) → u ≠ v := fun _ _ hu hv => efficientDom_closed_disjoint heff heD hfD hef hu hv
  -- No edges inside T
  have hno_ab : ¬G.Adj a b := efficientDom_block_indep (hg.trans' (by decide)) heff ha hb
  have hno_az : ¬G.Adj a z := fun h =>
    hzx (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD hed.symm
      ha ha hez hex h hax).2
  have hno_aw : ¬G.Adj a w := fun h =>
    hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hfD hfd.symm
      ha hb hfw hfy h hby).1
  have hno_bz : ¬G.Adj b z := fun h =>
    hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD hed.symm
      ha hb hex hez hax h).1
  have hno_bw : ¬G.Adj b w := fun h =>
    hwy (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hfD hfd.symm
      hb hb hfw hfy h hby).2
  have hTind : IsIndep G T := by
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
  -- No edge between D \ U and T, and disjointness
  have hno_DT : ∀ h ∈ D \ U, ∀ t ∈ T, ¬G.Adj h t := by
    intro h hh t ht hadj
    have hhD := (Finset.mem_sdiff.mp hh).1
    have hhU := (Finset.mem_sdiff.mp hh).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact efficientDom_closed_disjoint heff hhD hdD hhU.1 (Or.inr hadj) (Or.inr ha) rfl
    · exact efficientDom_closed_disjoint heff hhD hdD hhU.1 (Or.inr hadj) (Or.inr hb) rfl
    · exact efficientDom_closed_disjoint heff hhD heD hhU.2.1 (Or.inr hadj) (Or.inr hez) rfl
    · exact efficientDom_closed_disjoint heff hhD hfD hhU.2.2 (Or.inr hadj) (Or.inr hfw) rfl
  have hdisj_DT : Disjoint (D \ U) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hxD := (Finset.mem_sdiff.mp hx).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl | rfl
    · exact heff.1 d hdD x hxD ha
    · exact heff.1 d hdD x hxD hb
    · exact heff.1 e heD x hxD hez
    · exact heff.1 f hfD x hxD hfw
  have hSind : IsIndep G S := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huD | huT <;> rcases Finset.mem_union.mp hv with hvD | hvT
    · exact heff.1 u (Finset.mem_sdiff.mp huD).1 v (Finset.mem_sdiff.mp hvD).1 huv
    · exact hno_DT u huD v hvT huv
    · exact hno_DT v hvD u huT huv.symm
    · exact hTind u huT v hvT huv
  -- S is ve-dominating
  have hSve : IsVEDominating G S := by
    rw [isVEDominating_iff_indep_undom]
    intro u v hu hv huv
    have hloc : ∀ q, ¬IsDominatedBy G S q →
        (G.Adj d q ∧ q ≠ a ∧ q ≠ b) ∨ (G.Adj e q ∧ q ≠ x ∧ q ≠ z) ∨ (G.Adj f q ∧ q ≠ y ∧ q ≠ w) := by
      intro q hq
      obtain ⟨h, hhD, hq_or, _⟩ := efficientDom_exists_center heff q
      by_cases hhU : h ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hhU
        rcases hhU with rfl | rfl | rfl
        · rcases hq_or with rfl | hdq
          · exact (hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [T]), ha.symm⟩)).elim
          · exact Or.inl ⟨hdq, fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h']))),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩
        · rcases hq_or with rfl | heq
          · exact (hq (Or.inr ⟨z, Finset.mem_union_right _ (by simp [T]), hez.symm⟩)).elim
          · exact Or.inr (Or.inl ⟨heq,
              fun h' => hq (Or.inr ⟨a, Finset.mem_union_right _ (by simp [T]), h' ▸ hax⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩)
        · rcases hq_or with rfl | hfq
          · exact (hq (Or.inr ⟨w, Finset.mem_union_right _ (by simp [T]), hfw.symm⟩)).elim
          · exact Or.inr (Or.inr ⟨hfq,
              fun h' => hq (Or.inr ⟨b, Finset.mem_union_right _ (by simp [T]), h' ▸ hby⟩),
              fun h' => hq (Or.inl (Finset.mem_union_right _ (by simp [T, h'])))⟩)
      · exfalso
        have hhS : h ∈ S := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hhD, hhU⟩)
        rcases hq_or with rfl | hhq
        · exact hq (Or.inl hhS)
        · exact hq (Or.inr ⟨h, hhS, hhq⟩)
    rcases hloc u hu with ⟨hdu, hua, hub⟩ | ⟨heu, hux, huz⟩ | ⟨hfu, huy, huw⟩ <;>
      rcases hloc v hv with ⟨hdv, hva, hvb⟩ | ⟨hev, hvx, hvz⟩ | ⟨hfv, hvy, hvw⟩
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hdu hdv huv
    · exact hua (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD hed.symm
        hdu ha hev hex huv hax).1
    · exact hub (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hfD hfd.symm
        hdu hb hfv hfy huv hby).1
    · exact hva (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD hed.symm
        hdv ha heu hex huv.symm hax).1
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff heu hev huv
    · rcases hcov_ef u v heu hfv huv with rfl | rfl
      · exact huz rfl
      · exact hvw rfl
    · exact hvb (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hfD hfd.symm
        hdv hb hfu hfy huv.symm hby).1
    · rcases hcov_ef v u hev hfu huv.symm with rfl | rfl
      · exact hvz rfl
      · exact huw rfl
    · exact efficientDom_block_indep (hg.trans' (by decide)) heff hfu hfv huv
  -- Show S is minimal (every vertex of S has a private neighbor!)
  have hSmin : IsMinIndepVEDom G S := by
    rw [isMinIndepVEDom_iff_privNbrs ⟨hSind, hSve⟩]
    intro s hs
    rcases Finset.mem_union.mp hs with hsD | hsT
    · -- s = h ∈ D \ U: at most 2 vertices of C_h have a neighbor in T, while |C_h| ≥ 3!
      have hhD := (Finset.mem_sdiff.mp hsD).1
      have hhU := (Finset.mem_sdiff.mp hsD).2
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hhU
      have hsd : s ≠ d := hhU.1
      have hse : s ≠ e := hhU.2.1
      have hsf : s ≠ f := hhU.2.2
      -- Helper: at most one u ∈ C_h has a neighbor in {a, b}, at most one in {z}, at most one in {w},
      -- and ¬(a hits C_h ∧ z hits C_h), ¬(b hits C_h ∧ w hits C_h).
      have hnot_az : ∀ u₁ u₂, G.Adj s u₁ → G.Adj s u₂ → G.Adj a u₁ → G.Adj z u₂ → False := by
        intro u₁ u₂ hsu₁ hsu₂ hau₁ hzu₂
        by_cases hu : u₁ = u₂
        · subst hu
          refine no_cycle5 (hg.trans' (by decide)) hax hex.symm hez hzu₂ hau₁.symm
            (hd_e a e (Or.inr ha) (Or.inl rfl)) (hd_e a z (Or.inr ha) (Or.inr hez))
            hzx.symm
            (efficientDom_closed_disjoint heff heD hhD hse.symm (Or.inr hex) (Or.inr hsu₁))
            (efficientDom_closed_disjoint heff heD hhD hse.symm (Or.inl rfl) (Or.inr hsu₁))
        · refine no_cycle7 (hg.trans' (by decide)) hax hex.symm hez hzu₂ hsu₂.symm hsu₁ hau₁.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          have hd_s : ∀ p q, (p = d ∨ G.Adj d p) → (q = s ∨ G.Adj s q) → p ≠ q := fun _ _ hp hq => efficientDom_closed_disjoint heff hdD hhD hsd.symm hp hq
          have he_s : ∀ p q, (p = e ∨ G.Adj e p) → (q = s ∨ G.Adj s q) → p ≠ q := fun _ _ hp hq => efficientDom_closed_disjoint heff heD hhD hse.symm hp hq
          exact ⟨⟨hd_e a x (Or.inr ha) (Or.inr hex), hd_e a e (Or.inr ha) (Or.inl rfl),
              hd_e a z (Or.inr ha) (Or.inr hez), hd_s a u₂ (Or.inr ha) (Or.inr hsu₂),
              hd_s a s (Or.inr ha) (Or.inl rfl), hd_s a u₁ (Or.inr ha) (Or.inr hsu₁)⟩,
            ⟨hex.symm.ne, hzx.symm, he_s x u₂ (Or.inr hex) (Or.inr hsu₂),
              he_s x s (Or.inr hex) (Or.inl rfl), he_s x u₁ (Or.inr hex) (Or.inr hsu₁)⟩,
            ⟨hez.ne, he_s e u₂ (Or.inl rfl) (Or.inr hsu₂), hse.symm,
              he_s e u₁ (Or.inl rfl) (Or.inr hsu₁)⟩,
            ⟨he_s z u₂ (Or.inr hez) (Or.inr hsu₂), he_s z s (Or.inr hez) (Or.inl rfl),
              he_s z u₁ (Or.inr hez) (Or.inr hsu₁)⟩,
            ⟨hsu₂.symm.ne, Ne.symm hu⟩, hsu₁.ne⟩
      have hnot_bw : ∀ u₁ u₂, G.Adj s u₁ → G.Adj s u₂ → G.Adj b u₁ → G.Adj w u₂ → False := by
        intro u₁ u₂ hsu₁ hsu₂ hbu₁ hwu₂
        by_cases hu : u₁ = u₂
        · subst hu
          refine no_cycle5 (hg.trans' (by decide)) hby hfy.symm hfw hwu₂ hbu₁.symm
            (hd_f b f (Or.inr hb) (Or.inl rfl)) (hd_f b w (Or.inr hb) (Or.inr hfw))
            hwy.symm
            (efficientDom_closed_disjoint heff hfD hhD hsf.symm (Or.inr hfy) (Or.inr hsu₁))
            (efficientDom_closed_disjoint heff hfD hhD hsf.symm (Or.inl rfl) (Or.inr hsu₁))
        · refine no_cycle7 (hg.trans' (by decide)) hby hfy.symm hfw hwu₂ hsu₂.symm hsu₁ hbu₁.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          have hd_s : ∀ p q, (p = d ∨ G.Adj d p) → (q = s ∨ G.Adj s q) → p ≠ q := fun _ _ hp hq => efficientDom_closed_disjoint heff hdD hhD hsd.symm hp hq
          have hf_s : ∀ p q, (p = f ∨ G.Adj f p) → (q = s ∨ G.Adj s q) → p ≠ q := fun _ _ hp hq => efficientDom_closed_disjoint heff hfD hhD hsf.symm hp hq
          exact ⟨⟨hd_f b y (Or.inr hb) (Or.inr hfy), hd_f b f (Or.inr hb) (Or.inl rfl),
              hd_f b w (Or.inr hb) (Or.inr hfw), hd_s b u₂ (Or.inr hb) (Or.inr hsu₂),
              hd_s b s (Or.inr hb) (Or.inl rfl), hd_s b u₁ (Or.inr hb) (Or.inr hsu₁)⟩,
            ⟨hfy.symm.ne, hwy.symm, hf_s y u₂ (Or.inr hfy) (Or.inr hsu₂),
              hf_s y s (Or.inr hfy) (Or.inl rfl), hf_s y u₁ (Or.inr hfy) (Or.inr hsu₁)⟩,
            ⟨hfw.ne, hf_s f u₂ (Or.inl rfl) (Or.inr hsu₂), hsf.symm,
              hf_s f u₁ (Or.inl rfl) (Or.inr hsu₁)⟩,
            ⟨hf_s w u₂ (Or.inr hfw) (Or.inr hsu₂), hf_s w s (Or.inr hfw) (Or.inl rfl),
              hf_s w u₁ (Or.inr hfw) (Or.inr hsu₁)⟩,
            ⟨hsu₂.symm.ne, Ne.symm hu⟩, hsu₁.ne⟩
      -- Show the subset of C_s having a neighbor in T has card ≤ 2
      let hit : Finset V := (G.neighborFinset s).filter (fun u => ∃ t ∈ T, G.Adj t u)
      have hhit_le2 : hit.card ≤ 2 := by
        by_contra hgt
        have hge3' : 3 ≤ hit.card := by omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < hit.card)
        let rest1 := hit.erase u₁
        have hge2' : 2 ≤ rest1.card := by simp only [rest1, Finset.card_erase_of_mem hu₁]; omega
        obtain ⟨u₂, hu₂', u₃, hu₃', hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < rest1.card)
        have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂').1.symm
        have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₃').1.symm
        have hu₂ : u₂ ∈ hit := (Finset.mem_erase.mp hu₂').2
        have hu₃ : u₃ ∈ hit := (Finset.mem_erase.mp hu₃').2
        have hsu₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hu₁).1
        have hsu₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hu₂).1
        have hsu₃ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hu₃).1
        obtain ⟨t₁, ht₁T, ht₁⟩ := (Finset.mem_filter.mp hu₁).2
        obtain ⟨t₂, ht₂T, ht₂⟩ := (Finset.mem_filter.mp hu₂).2
        obtain ⟨t₃, ht₃T, ht₃⟩ := (Finset.mem_filter.mp hu₃).2
        -- Classify each t_i ∈ {a, b, z, w}: at most one u can hit {a, b}, at most one z, at most one w!
        have ab_uniq : ∀ u v, G.Adj s u → G.Adj s v → (G.Adj a u ∨ G.Adj b u) → (G.Adj a v ∨ G.Adj b v) → u = v := by
          intro u v hsu hsv h1 h2
          rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
          · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hhD hsd.symm ha ha hsu hsv h1a h2a).2
          · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hhD hsd.symm ha hb hsu hsv h1a h2b).2
          · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hhD hsd.symm hb ha hsu hsv h1b h2a).2
          · exact (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hhD hsd.symm hb hb hsu hsv h1b h2b).2
        have z_uniq : ∀ u v, G.Adj s u → G.Adj s v → G.Adj z u → G.Adj z v → u = v := fun u v hsu hsv h1 h2 =>
          (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff heD hhD hse.symm hez hez hsu hsv h1 h2).2
        have w_uniq : ∀ u v, G.Adj s u → G.Adj s v → G.Adj w u → G.Adj w v → u = v := fun u v hsu hsv h1 h2 =>
          (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hfD hhD hsf.symm hfw hfw hsu hsv h1 h2).2
        -- Every u ∈ hit satisfies one of three tags: ab (0), z (1), or w (2), and each tag holds for ≤ 1 u!
        -- Actually even cleaner: any subset of {u₁, u₂, u₃} of size 3 must contain an ab-hit, a z-hit, and a w-hit!
        have has_ab : ∃ u ∈ hit, G.Adj a u ∨ G.Adj b u := by
          by_contra hno_ab
          push Not at hno_ab
          -- Then all 3 of u₁, u₂, u₃ are hit by z or w -> two share z or two share w!
          have hzw : ∀ u ∈ hit, G.Adj z u ∨ G.Adj w u := fun u hu => by
            obtain ⟨t, htT, htu⟩ := (Finset.mem_filter.mp hu).2
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
            rcases htT with rfl | rfl | rfl | rfl
            · exact ((hno_ab u hu).1 htu).elim
            · exact ((hno_ab u hu).2 htu).elim
            · exact Or.inl htu
            · exact Or.inr htu
          rcases hzw u₁ hu₁ with h1 | h1 <;> rcases hzw u₂ hu₂ with h2 | h2 <;> rcases hzw u₃ hu₃ with h3 | h3
          · exact hu12 (z_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (z_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu13 (z_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu23 (w_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu23 (z_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu13 (w_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu12 (w_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (w_uniq _ _ hsu₁ hsu₂ h1 h2)
        have has_z : ∃ u ∈ hit, G.Adj z u := by
          by_contra hno_z
          push Not at hno_z
          have habw : ∀ u ∈ hit, (G.Adj a u ∨ G.Adj b u) ∨ G.Adj w u := fun u hu => by
            obtain ⟨t, htT, htu⟩ := (Finset.mem_filter.mp hu).2
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
            rcases htT with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl htu)
            · exact Or.inl (Or.inr htu)
            · exact (hno_z u hu htu).elim
            · exact Or.inr htu
          rcases habw u₁ hu₁ with h1 | h1 <;> rcases habw u₂ hu₂ with h2 | h2 <;> rcases habw u₃ hu₃ with h3 | h3
          · exact hu12 (ab_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (ab_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu13 (ab_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu23 (w_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu23 (ab_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu13 (w_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu12 (w_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (w_uniq _ _ hsu₁ hsu₂ h1 h2)
        have has_w : ∃ u ∈ hit, G.Adj w u := by
          by_contra hno_w
          push Not at hno_w
          have habz : ∀ u ∈ hit, (G.Adj a u ∨ G.Adj b u) ∨ G.Adj z u := fun u hu => by
            obtain ⟨t, htT, htu⟩ := (Finset.mem_filter.mp hu).2
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
            rcases htT with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl htu)
            · exact Or.inl (Or.inr htu)
            · exact Or.inr htu
            · exact (hno_w u hu htu).elim
          rcases habz u₁ hu₁ with h1 | h1 <;> rcases habz u₂ hu₂ with h2 | h2 <;> rcases habz u₃ hu₃ with h3 | h3
          · exact hu12 (ab_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (ab_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu13 (ab_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu23 (z_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu23 (ab_uniq _ _ hsu₂ hsu₃ h2 h3)
          · exact hu13 (z_uniq _ _ hsu₁ hsu₃ h1 h3)
          · exact hu12 (z_uniq _ _ hsu₁ hsu₂ h1 h2)
          · exact hu12 (z_uniq _ _ hsu₁ hsu₂ h1 h2)
        obtain ⟨uab, huab_m, huab⟩ := has_ab
        obtain ⟨uz, huz_m, huz⟩ := has_z
        obtain ⟨uw, huw_m, huw⟩ := has_w
        have hsuab := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp huab_m).1
        have hsuz := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp huz_m).1
        have hsuw := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp huw_m).1
        rcases huab with hau | hbu
        · exact hnot_az uab uz hsuab hsuz hau huz
        · exact hnot_bw uab uw hsuab hsuw hbu huw
      -- So some u ∈ C_s \ hit exists and is a private neighbor of s in S!
      have hrem_ne : ((G.neighborFinset s) \ hit).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := hge3 s hhD
        have h2 : (Finset.filter (fun u => ∃ t ∈ T, G.Adj t u) (G.neighborFinset s)).card ≤ 2 := hhit_le2
        omega
      obtain ⟨u, hu⟩ := hrem_ne
      have hsu := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hu).1
      have hnoT : ∀ t ∈ T, ¬G.Adj t u := fun t ht htu =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, t, ht, htu⟩)
      refine ⟨u, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hsu, ?_⟩⟩
      rintro (hu_in | ⟨d', hd', hd'u⟩)
      · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hu_in) with hu_er | huT
        · exact heff.1 s hhD u (Finset.mem_sdiff.mp hu_er).1 hsu
        · exact hno_DT s hsD u huT hsu
      · have hd'ne : d' ≠ s := (Finset.mem_erase.mp hd').1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'T
        · exact efficientDom_closed_disjoint heff hhD (Finset.mem_sdiff.mp hd'er).1 hd'ne.symm
            (Or.inr hsu) (Or.inr hd'u) rfl
        · exact hnoT d' hd'T hd'u
    · -- s ∈ T = {a, b, z, w}: private neighbors are x, y, e, f respectively!
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
      rcases hsT with hs_a | hs_b | hs_z | hs_w
      · subst s
        -- a: x is private neighbor (wx would give 7-cycle d-a-x-w-f-y-b-d)
        refine ⟨x, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hax, ?_⟩⟩
        rintro (hx_in | ⟨d', hd', hd'x⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hx_in) with hx_er | hxT
          · exact hxD (Finset.mem_sdiff.mp hx_er).1
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with h1 | h1 | h1 | h1
            · exact hax.ne h1.symm
            · exact hd_e b x (Or.inr hb) (Or.inr hex) h1.symm
            · exact hzx h1.symm
            · exact he_f x w (Or.inr hex) (Or.inr hfw) h1
        · have hd'ne : d' ≠ a := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'T
          · have hd'D := (Finset.mem_sdiff.mp hd'er).1
            have hd'e : d' ≠ e := fun h => (Finset.mem_sdiff.mp hd'er).2 (by simp [U, h])
            exact efficientDom_closed_disjoint heff hd'D heD hd'e (Or.inr hd'x) (Or.inr hex) rfl
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
            rcases hd'T with h1 | h1 | h1 | h1
            · exact hd'ne h1
            · subst d'; exact hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD heD
                hed.symm ha hb hex hex hax hd'x).1
            · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff hez hex hd'x
            · subst d'; refine no_cycle7 (hg.trans' (by decide)) ha hax hd'x.symm hfw.symm hfy hby.symm hb.symm ?_
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨ha.ne, hd_e d x (Or.inl rfl) (Or.inr hex), hd_f d w (Or.inl rfl) (Or.inr hfw),
                  hfd.symm, hd_f d y (Or.inl rfl) (Or.inr hfy), hb.ne⟩,
                ⟨hd_e a x (Or.inr ha) (Or.inr hex), hd_f a w (Or.inr ha) (Or.inr hfw),
                  hd_f a f (Or.inr ha) (Or.inl rfl), hd_f a y (Or.inr ha) (Or.inr hfy), hab⟩,
                ⟨he_f x w (Or.inr hex) (Or.inr hfw), he_f x f (Or.inr hex) (Or.inl rfl),
                  he_f x y (Or.inr hex) (Or.inr hfy), (hd_e b x (Or.inr hb) (Or.inr hex)).symm⟩,
                ⟨hfw.symm.ne, hwy, (hd_f b w (Or.inr hb) (Or.inr hfw)).symm⟩,
                ⟨hfy.ne, (hd_f b f (Or.inr hb) (Or.inl rfl)).symm⟩, (hd_f b y (Or.inr hb) (Or.inr hfy)).symm⟩
      · subst s
        -- b: y is private neighbor (zy would give 7-cycle d-b-y-z-e-x-a-d)
        refine ⟨y, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hby, ?_⟩⟩
        rintro (hy_in | ⟨d', hd', hd'y⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hy_in) with hy_er | hyT
          · exact hyD (Finset.mem_sdiff.mp hy_er).1
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
            rcases hyT with h1 | h1 | h1 | h1
            · exact hd_f a y (Or.inr ha) (Or.inr hfy) h1.symm
            · exact hby.ne h1.symm
            · exact he_f z y (Or.inr hez) (Or.inr hfy) h1.symm
            · exact hwy h1.symm
        · have hd'ne : d' ≠ b := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'T
          · have hd'D := (Finset.mem_sdiff.mp hd'er).1
            have hd'f : d' ≠ f := fun h => (Finset.mem_sdiff.mp hd'er).2 (by simp [U, h])
            exact efficientDom_closed_disjoint heff hd'D hfD hd'f (Or.inr hd'y) (Or.inr hfy) rfl
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
            rcases hd'T with h1 | h1 | h1 | h1
            · subst d'; exact hab (efficientDom_block_at_most_one_edge (hg.trans' (by decide)) heff hdD hfD
                hfd.symm ha hb hfy hfy hd'y hby).1
            · exact hd'ne h1
            · subst d'; refine no_cycle7 (hg.trans' (by decide)) hb hby hd'y.symm hez.symm hex hax.symm ha.symm ?_
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨hb.ne, hd_f d y (Or.inl rfl) (Or.inr hfy), hd_e d z (Or.inl rfl) (Or.inr hez),
                  hed.symm, hd_e d x (Or.inl rfl) (Or.inr hex), ha.ne⟩,
                ⟨hd_f b y (Or.inr hb) (Or.inr hfy), hd_e b z (Or.inr hb) (Or.inr hez),
                  hd_e b e (Or.inr hb) (Or.inl rfl), hd_e b x (Or.inr hb) (Or.inr hex), hab.symm⟩,
                ⟨(he_f z y (Or.inr hez) (Or.inr hfy)).symm, (he_f e y (Or.inl rfl) (Or.inr hfy)).symm,
                  (he_f x y (Or.inr hex) (Or.inr hfy)).symm, (hd_f a y (Or.inr ha) (Or.inr hfy)).symm⟩,
                ⟨hez.symm.ne, hzx, (hd_e a z (Or.inr ha) (Or.inr hez)).symm⟩,
                ⟨hex.ne, (hd_e a e (Or.inr ha) (Or.inl rfl)).symm⟩, (hd_e a x (Or.inr ha) (Or.inr hex)).symm⟩
            · subst d'; exact efficientDom_block_indep (hg.trans' (by decide)) heff hfw hfy hd'y
      · subst s
        -- z: e is private neighbor
        refine ⟨e, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hez.symm, ?_⟩⟩
        rintro (he_in | ⟨d', hd', hd'e⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase he_in) with he_er | heT
          · exact (Finset.mem_sdiff.mp he_er).2 (by simp [U])
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
            rcases heT with h1 | h1 | h1 | h1
            · exact hd_e a e (Or.inr ha) (Or.inl rfl) h1.symm
            · exact hd_e b e (Or.inr hb) (Or.inl rfl) h1.symm
            · exact hez.ne h1
            · exact he_f e w (Or.inl rfl) (Or.inr hfw) h1
        · have hd'ne : d' ≠ z := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'T
          · exact heff.1 d' (Finset.mem_sdiff.mp hd'er).1 e heD hd'e
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
            rcases hd'T with h1 | h1 | h1 | h1
            · subst d'; exact efficientDom_closed_disjoint heff hdD heD hed.symm (Or.inr ha) (Or.inr hd'e.symm) rfl
            · subst d'; exact efficientDom_closed_disjoint heff hdD heD hed.symm (Or.inr hb) (Or.inr hd'e.symm) rfl
            · exact hd'ne h1
            · subst d'; exact efficientDom_closed_disjoint heff hfD heD hef.symm (Or.inr hfw) (Or.inr hd'e.symm) rfl
      · subst s
        -- w: f is private neighbor
        refine ⟨f, (mem_privNbrs_iff_not_dom hSind hs).mpr ⟨hfw.symm, ?_⟩⟩
        rintro (hf_in | ⟨d', hd', hd'f⟩)
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hf_in) with hf_er | hfT
          · exact (Finset.mem_sdiff.mp hf_er).2 (by simp [U])
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hfT
            rcases hfT with h1 | h1 | h1 | h1
            · exact hd_f a f (Or.inr ha) (Or.inl rfl) h1.symm
            · exact hd_f b f (Or.inr hb) (Or.inl rfl) h1.symm
            · exact he_f z f (Or.inr hez) (Or.inl rfl) h1.symm
            · exact hfw.ne h1
        · have hd'ne : d' ≠ w := (Finset.mem_erase.mp hd').1
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd') with hd'er | hd'T
          · exact heff.1 d' (Finset.mem_sdiff.mp hd'er).1 f hfD hd'f
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd'T
            rcases hd'T with h1 | h1 | h1 | h1
            · subst d'; exact efficientDom_closed_disjoint heff hdD hfD hfd.symm (Or.inr ha) (Or.inr hd'f.symm) rfl
            · subst d'; exact efficientDom_closed_disjoint heff hdD hfD hfd.symm (Or.inr hb) (Or.inr hd'f.symm) rfl
            · subst d'; exact efficientDom_closed_disjoint heff heD hfD hef (Or.inr hez) (Or.inr hd'f.symm) rfl
            · exact hd'ne h1
  -- Contradiction: |S| = |D| + 1
  have hUsub : U ⊆ D := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hUcard : U.card = 3 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp [hed.symm, hfd.symm]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by
          simp [hab, hd_e a z (Or.inr ha) (Or.inr hez), hd_f a w (Or.inr ha) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by
          simp [hd_e b z (Or.inr hb) (Or.inr hez), hd_f b w (Or.inr hb) (Or.inr hfw)]),
      Finset.card_insert_of_notMem (by simp [he_f z w (Or.inr hez) (Or.inr hfw)]),
      Finset.card_singleton]
  have hScard : S.card = D.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_DT, Finset.card_sdiff_of_subset hUsub, hUcard, hTcard]
    have hD3 : 3 ≤ D.card := hUcard ▸ Finset.card_le_card hUsub
    omega
  have heq := hwvc D S hDmin hSmin
  omega

end LowCenter

end WellVECovered
