module

public import HamiltonianTimeGraphs.Padding

/-! # Padding preserves every old block of a canonical decomposition -/

@[expose] public section

namespace TimeGraph.Pad

variable {n : ℕ}

/-- Add the old missing edges in their original order, before any other edges. -/
noncomputable def filtration (D : Filtration (n + 2)) : Filtration (n + 3) :=
  Filtration.startingWith (graph D.G) (D.order.map shift) (D.nodup.map shift_injective) (by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact mt (shift_mem d D.G).mp ((D.missing d).mp hd))

variable {D : Filtration (n + 2)}

theorem k_le (D : Filtration (n + 2)) : D.k ≤ (filtration D).k := by
  simp [Filtration.k, filtration, Filtration.startingWith]

theorem step {m : ℕ} {e : Edge (n + 2)} (hm : D.Step m e) :
    (filtration D).Step m (shift e) := by
  obtain ⟨i, hi, rfl, rfl⟩ := hm
  refine ⟨i, hi.trans_le (k_le D), rfl, ?_⟩
  have hi' : i < (D.order.map shift).length := by simpa [Filtration.k] using hi
  simp only [filtration, Filtration.startingWith, List.getElem_append_left hi', List.getElem_map]

theorem graph_eq {i : ℕ} (hi : i ≤ D.k) :
    (filtration D).graph i = graph (D.graph i) := by
  have hi' : i ≤ (D.order.map shift).length := by simpa [Filtration.k] using hi
  unfold Filtration.graph
  simp only [filtration, Filtration.startingWith, List.take_append_of_le_length hi',
    ← List.map_take, List.toFinset_map, graph, Finset.image_union]
  exact Finset.union_right_comm _ _ _

theorem paths_eq {i : ℕ} (hi : i ≤ D.k) :
    (filtration D).paths i = path '' D.paths i := by
  ext q
  simp only [Filtration.paths, Set.mem_ofPred_eq, graph_eq hi, admitted_iff, Set.mem_image]

@[simp] theorem level_path (D : Filtration (n + 2)) (p : Path (n + 2)) :
    (filtration D).level (path p) = D.level p := by
  have hiff : ∀ i ≤ D.k, (filtration D).level (path p) ≤ i ↔ D.level p ≤ i := by
    intro i hi
    rw [Filtration.level_le_iff, Filtration.level_le_iff, graph_eq hi, admits_path]
  have hu := (hiff _ (D.level_le p)).mpr le_rfl
  exact le_antisymm hu ((hiff _ (hu.trans (D.level_le p))).mp le_rfl)

theorem independent {B : Set (Path (n + 2))} (h : LinearIndepOn F₂ T B) :
    LinearIndepOn F₂ T (path '' B) := by
  apply LinearIndepOn.image_of_comp
  apply LinearIndepOn.of_comp (LinearMap.funLeft F₂ F₂ shift)
  have he : (LinearMap.funLeft F₂ F₂ shift) ∘ (T ∘ path) = (T (n := n + 2)) := by
    funext p d
    exact T_shift p d
  rw [he]
  exact h

/-- The padded basis is canonical through stage k. Complete it for the rest
of the complement using the general basis extension theorem. -/
theorem canonical {B : Set (Path (n + 2))} (hB : D.Canonical B) :
    ∃ C, (filtration D).Canonical C ∧ path '' B ⊆ C := by
  apply Filtration.complete_basis (k_le D) (independent hB.independent)
  · rw [paths_eq (le_refl D.k), D.paths_last]
    exact Set.image_mono (Set.subset_univ B)
  · intro i hi
    rw [paths_eq hi.le, ← Set.image_inter path_injective, graph_eq hi.le]
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := admitted_iff.mp hq
    have hm : T p ∈ Submodule.span F₂ (T '' (B ∩ D.paths i)) := by
      rw [hB.span_eq i hi.le]
      exact Submodule.subset_span ⟨p, hp, rfl⟩
    have hv := Submodule.apply_mem_span_image_of_mem_span vector hm
    simpa only [SetLike.mem_coe, Set.image_image, vector_T] using hv

theorem component_shift (D : Filtration (n + 2)) (A : Finset (Path (n + 2)))
    (i : ℕ) (e : Edge (n + 2)) :
    (filtration D).component (A.image path) i (shift e) = D.component A i e := by
  simp only [Filtration.component, Finset.filter_image, level_path, Finset.sum_apply]
  rw [Finset.sum_image path_injective.injOn]
  simp only [T_shift]

/-- A counterexample of any order ≥ 2 yields one of the next order. -/
theorem cancellation_down (hc : Cancellation (n + 3)) : Cancellation (n + 2) := by
  intro D B g gc A hB hg hs hx m e hm hmk
  obtain ⟨C, hC, hsub⟩ := canonical hB
  have hA : (↑(A.image path) : Set (Path (n + 3))) ⊆ C := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hsub ⟨p, hx.in_basis hp, rfl⟩
  have hP : P (pair g) = ∑ q ∈ A.image path, T q := by
    rw [project_pair hg, hx.project, map_sum, Finset.sum_image path_injective.injOn]
    simp only [vector_T]
  have hx' := expansion_of_project hA (pair_mem hg) hP
  have hs' : Supported (filtration D).G (pair g) := pair_supported hs
  have hz := hc (filtration D) C _ _ _ hC (pair_mem hg) hs' hx' m _ (step hm)
    (hmk.trans_le (k_le D))
  rw [Filtration.tail_eq_component hs' hx' (step hm), component_shift] at hz
  rw [Filtration.tail_eq_component hs hx hm]
  exact hz

end TimeGraph.Pad
