import WellVECovered.GirthEight
import WellVECovered.GirthSeven

/-!
# Compile-Time Axiom Audit

This file uses `#guard_msgs in #print axioms` to verify at compile time that EVERY exported
theorem and core definition-bridge lemma in this formalization depends **only** on Lean's
three standard logical axioms `propext`, `Classical.choice`, and `Quot.sound` (with zero
`sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, and zero custom axioms).
-/

/-- info: 'WellVECovered.isMinIndepVEDom_iff_indep_and_minVEDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.isMinIndepVEDom_iff_indep_and_minVEDom

/-- info: 'WellVECovered.isWellVEDominated_imp_isWellVECovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.isWellVEDominated_imp_isWellVECovered

/-- info: 'WellVECovered.efficientDom_block_at_most_one_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.efficientDom_block_at_most_one_edge

/-- info: 'WellVECovered.exists_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.exists_efficient_dom

/-- info: 'WellVECovered.exists_deg_two_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.exists_deg_two_center

/-- info: 'WellVECovered.nine_cycle_two_deg_two_iso_cycleGraph9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.nine_cycle_two_deg_two_iso_cycleGraph9

/-- info: 'WellVECovered.wellVECovered_girth_ge_eight_iso_cycleGraph9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.wellVECovered_girth_ge_eight_iso_cycleGraph9

/--
info: 'WellVECovered.wellVECovered_girth_ge_eight_iff_iso_cycleGraph9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WellVECovered.wellVECovered_girth_ge_eight_iff_iso_cycleGraph9

/-- info: 'WellVECovered.no_wellVECovered_girth_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_wellVECovered_girth_8

/-- info: 'WellVECovered.no_wellVECovered_girth_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_wellVECovered_girth_ge_10

/-- info: 'WellVECovered.no_wellVECovered_delta3_girth_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_wellVECovered_delta3_girth_ge_8

/-- info: 'WellVECovered.cycleGraph9_isWellVEDominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.cycleGraph9_isWellVEDominated

/-- info: 'WellVECovered.cycleGraph9_isWellVECovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.cycleGraph9_isWellVECovered

/-- info: 'WellVECovered.proper_wellVECovered_girth_le_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.proper_wellVECovered_girth_le_7

/-- info: 'WellVECovered.exists_deg_three_center_g7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.exists_deg_three_center_g7

/-- info: 'WellVECovered.no_delta_ge_4_girth_7_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_delta_ge_4_girth_7_efficient_dom

/-- info: 'WellVECovered.quotient_complete_g7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.quotient_complete_g7

/-- info: 'WellVECovered.quotient_unique_edge_g7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.quotient_unique_edge_g7

/-- info: 'WellVECovered.deg_three_density_g7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.deg_three_density_g7

/-- info: 'WellVECovered.moore_cauchy_schwarz_g7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.moore_cauchy_schwarz_g7

/-- info: 'WellVECovered.no_max_deg_le_4_girth_7_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_max_deg_le_4_girth_7_efficient_dom

/-- info: 'WellVECovered.no_regular_girth_7_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_regular_girth_7_efficient_dom

/-- info: 'WellVECovered.no_connected_girth_7_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_connected_girth_7_efficient_dom

/-- info: 'WellVECovered.no_girth_7_efficient_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WellVECovered.no_girth_7_efficient_dom
