module

public import HamiltonianTimeGraphs.Filtration

/-! # Canonical bases and extension from a prescribed initial segment -/

@[expose] public section

namespace TimeGraph

variable {n : ℕ}

/-- Add a path using an edge unused by all previously chosen paths. -/
theorem insert_of_pivot {S : Set (Path n)} {p : Path n} (e : Edge n)
    (hp : T p e = 1) (hS : ∀ q ∈ S, T q e = 0) (hi : LinearIndepOn F₂ T S) :
    LinearIndepOn F₂ T (insert p S) := by
  apply hi.insert
  intro hm
  have hz : T p e = 0 := by
    generalize T p = v at hm ⊢
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact hS q hq
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ hv => simp [hv]
  exact one_ne_zero (hp.symm.trans hz)

namespace Filtration

variable (D : Filtration n)

/-- The basis indices are permutations. Its prefix through `i` is exactly
`B ∩ D.paths i`. Independence restricts to every prefix. -/
structure Canonical (B : Set (Path n)) : Prop where
  independent : LinearIndepOn F₂ T B
  span_eq : ∀ i ≤ D.k, Submodule.span F₂ (T '' (B ∩ D.paths i)) = H (D.graph i)

variable {D} {B : Set (Path n)}

theorem Canonical.prefix_independent (h : D.Canonical B) (i : ℕ) :
    LinearIndepOn F₂ T (B ∩ D.paths i) :=
  h.independent.mono Set.inter_subset_left

theorem Canonical.full_span (h : D.Canonical B) :
    Submodule.span F₂ (T '' B) = H (Finset.univ : Graph n) := by
  simpa using h.span_eq D.k le_rfl

/-- Extend inside the paths available at this stage, then proceed to the next.
All earlier spans are preserved since no old path is discarded. -/
theorem complete_basis {S : Set (Path n)} {r : ℕ} (hr : r ≤ D.k)
    (hi : LinearIndepOn F₂ T S) (hS : S ⊆ D.paths r)
    (earlier : ∀ i < r, H (D.graph i) ≤ Submodule.span F₂ (T '' (S ∩ D.paths i))) :
    ∃ B, D.Canonical B ∧ S ⊆ B := by
  let U := hi.extend hS
  have hSU : S ⊆ U := hi.subset_extend hS
  have hU : U ⊆ D.paths r := hi.extend_subset hS
  have hI : LinearIndepOn F₂ T U := hi.linearIndepOn_extend hS
  have spans : ∀ i ≤ r, Submodule.span F₂ (T '' (U ∩ D.paths i)) = H (D.graph i) := by
    intro i hir
    refine le_antisymm (Submodule.span_mono (Set.image_mono Set.inter_subset_right)) ?_
    rcases hir.eq_or_lt with rfl | hlt
    · rw [Set.inter_eq_self_of_subset_left hU]
      exact (hi.span_image_extend_eq_span_image hS).ge
    · exact (earlier i hlt).trans
        (Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left _ hSU)))
  by_cases he : r = D.k
  · subst r
    exact ⟨U, ⟨hI, spans⟩, hSU⟩
  · have hn : r + 1 ≤ D.k := by omega
    obtain ⟨B, hB, hUB⟩ := complete_basis hn hI (hU.trans (D.paths_mono (Nat.le_succ r)))
      (fun i hil => (spans i (by omega)).ge)
    exact ⟨B, hB, hSU.trans hUB⟩
termination_by D.k - r

/-- A useful finite certificate: before `r` all admitted paths were selected.
At `r` we may prescribe any additional independent paths. -/
theorem complete_of_contains_earlier {S : Set (Path n)} {r : ℕ} (hr : r ≤ D.k)
    (hi : LinearIndepOn F₂ T S) (hS : S ⊆ D.paths r)
    (early : ∀ i < r, D.paths i ⊆ S) :
    ∃ B, D.Canonical B ∧ S ⊆ B := by
  apply complete_basis hr hi hS
  intro i hir
  rw [Set.inter_eq_self_of_subset_right (early i hir)]
  exact le_rfl

end Filtration
end TimeGraph
