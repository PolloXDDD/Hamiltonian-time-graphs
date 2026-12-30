module

public import HamiltonianTimeGraphs.ExampleBasis

/-! # A counterexample to the strict-tail cancellation conjecture -/

@[expose] public section

namespace TimeGraph

namespace Six

/-- The closed part of the decomposition. -/
noncomputable def gc : Vector₂ 6 := g - ∑ p ∈ A, TP p

namespace Starts

variable {D : Filtration 6} (h : Starts D)
include h

/-- With the prescribed four edges, all the hypotheses hold simultaneously. -/
theorem witness : ∃ B, D.Canonical B ∧ g ∈ HP 6 ∧ Supported D.G g ∧ Expansion B g gc A := by
  obtain ⟨B, hB, hsub⟩ := h.canonical
  exact ⟨B, hB, g_mem, h.base.symm ▸ g_supported,
    expansion_of_project (A_subset_seed.trans hsub) g_mem project⟩

theorem component_one : D.component A 1 = T p423501 := by
  rw [D.component_succ A 0, h.graph1, D.graph_zero, h.base]
  apply funext
  decide +kernel

theorem component_three : D.component A 3 = T p423510 := by
  rw [D.component_succ A 2, h.graph3, h.graph2]
  apply funext
  decide +kernel

theorem component_four :
    D.component A 4 = T p324510 + T p524301 + T p124503 + T p124305 := by
  rw [D.component_succ A 3, h.graph4, h.graph3]
  apply funext
  decide +kernel

/-- The first block has value one rather than zero. -/
theorem first_value : valueAt 0 (D.component A 1) = 1 := by
  rw [h.component_one, valueAt_T]

theorem tail_one : ∑ i ∈ Finset.Ioc 1 D.k, D.component A i e₁ = 1 := by
  obtain ⟨_, _, _, hs, hx⟩ := h.witness
  rw [Filtration.tail_eq_component hs hx h.first, ← h.first.value_component A 0]
  exact h.first_value

theorem tail_three : ∑ i ∈ Finset.Ioc 3 D.k, D.component A i e₃ = 1 := by
  obtain ⟨_, _, _, hs, hx⟩ := h.witness
  rw [Filtration.tail_eq_component hs hx h.third, ← h.third.value_component A 0,
    h.component_three, valueAt_T]

end Starts
end Six

/-- Dutta's Conjecture 1 fails already at order six, with m = 1. -/
theorem not_cancellation_six : ¬ Cancellation 6 := by
  intro hc
  obtain ⟨D, h⟩ := Six.exists_starts
  obtain ⟨B, hB, hg, hs, hx⟩ := h.witness
  have hk : 1 < D.k := lt_of_lt_of_le (by decide : 1 < 4) h.fourth.bounds.2
  have hz := hc D B Six.g Six.gc Six.A hB hg hs hx 1 Six.e₁ h.first hk
  exact one_ne_zero (h.tail_one.symm.trans hz)

theorem not_universal_cancellation : ¬ ∀ n, Cancellation n :=
  fun hc => not_cancellation_six (hc 6)

end TimeGraph
