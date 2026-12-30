module

public import HamiltonianTimeGraphs.Counterexample

/-!
# What the support condition does not control

The closed term can have nonzero forbidden rows. Moreover, even with the
graph, the order of the complement and g fixed, the result depends on the
choice of canonical basis.
-/

@[expose] public section

namespace TimeGraph.Six

/-- This off-diagonal entry of the closed term cancels the contribution
from 423510. -/
theorem closed_term : P gc = 0 ∧ gc e₁ e₃ = 1 :=
  ⟨(expansion_of_project A_subset_seed g_mem project).closed, by decide +kernel⟩

/-- The linear relation behind the two different choices in block four. -/
theorem exchange :
    T p324501 = T p423501 + T p423510 + T p324510 := by
  apply funext
  decide +kernel

/-- Coefficient support after selecting 324501 in place of 324510. -/
noncomputable def other : Finset (Path 6) := {p324501, p524301, p124503, p124305}

theorem other_project : P g = ∑ p ∈ other, T p := by
  rw [project]
  apply funext
  decide +kernel

namespace Starts

variable {D : Filtration 6} (h : Starts D)
include h

/-- With the other choice every coefficient equal to one is in block four. -/
theorem other_level (p : Path 6) (hp : p ∈ other) : D.level p = 4 := by
  rw [D.level_succ_iff p 3, h.graph4, h.graph3]
  have hcheck : ∀ q ∈ other, Admits G₄ q ∧ ¬ Admits G₃ q := by decide +kernel
  exact hcheck p hp

theorem other_basis :
    ∃ C gc', D.Canonical C ∧ Expansion C g gc' other ∧
      ∀ m e, D.Step m e → ∑ i ∈ Finset.Ioc m D.k, D.component other i e = 0 := by
  obtain ⟨C, hC, hseed⟩ := h.canonical (Or.inr rfl)
  have hsub : (other : Set (Path 6)) ⊆ seed p324501 := by
    intro p hp
    simp only [other, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [seed, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hx := expansion_of_project (hsub.trans hseed) g_mem other_project
  have hs : Supported D.G g := h.base.symm ▸ g_supported
  refine ⟨C, _, hC, hx, ?_⟩
  intro m e hm
  rw [Filtration.tail_eq_component hs hx hm, Filtration.component]
  by_cases h4 : m = 4
  · rw [Finset.filter_true_of_mem (fun p hp => (h.other_level p hp).trans h4.symm),
      ← other_project]
    exact hs e hm.missing e
  · rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hp
    exact (h4 (hl.symm.trans (h.other_level p ha))).elim

/-- In the original basis the highest nonzero block cannot be the projection
of *any* supported pair vector, as it is nonzero on e₃. This also obstructs
the proposed lifting step of Conjecture 2 in the same paper. -/
theorem last_block :
    (∀ i, 4 < i → D.component A i = 0) ∧
    ¬ ∃ g' : Vector₂ 6, Supported D.G g' ∧ P g' = D.component A 4 := by
  constructor
  · intro i hi
    unfold Filtration.component
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hp
    have hcheck : ∀ q ∈ A, Admits G₄ q := by decide +kernel
    have hle : D.level p ≤ 4 := (D.level_le_iff _ _).mpr (h.graph4.symm ▸ hcheck p ha)
    omega
  · rintro ⟨g', hs, hP⟩
    have hz : P g' e₃ = 0 := hs e₃ h.third.missing e₃
    rw [hP, h.component_four] at hz
    exact (by decide +kernel : (T p324510 + T p524301 + T p124503 + T p124305) e₃ ≠ 0) hz

end Starts
end TimeGraph.Six
