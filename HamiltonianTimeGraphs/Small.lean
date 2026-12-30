module

public import HamiltonianTimeGraphs.Cancellation

/-!
# Why six is the first possible order

When n ≤ 5, any fixed time edge can be paired with a second time edge of
the same path to identify the entire permutation. This makes the full row
condition much stronger than its diagonal part.
-/

@[expose] public section

namespace TimeGraph

variable {n : ℕ}

/-- Two times, one prescribed, cover all but at most one of the positions. -/
private theorem cover_positions (hn : n ≤ 5) (t : Fin (n - 1)) :
    ∃ (u : Fin (n - 1)) (r : Fin n), ∀ i : Fin n,
      i.val = t.val ∨ i.val = t.val + 1 ∨ i.val = u.val ∨ i.val = u.val + 1 ∨ i = r := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> revert t <;> decide +kernel

/-- A bijection is determined by all its values except one. -/
private theorem agree_except {p q : Path n} (r : Fin n) (h : ∀ i, i ≠ r → p i = q i) :
    p = q := by
  apply Equiv.ext
  intro i
  by_cases hi : i = r
  · subst i
    obtain ⟨j, hj⟩ := q.surjective (p r)
    by_cases hjr : j = r
    · exact (hjr ▸ hj : q r = p r).symm
    · exact (hjr (p.injective ((h j hjr).trans hj))).elim
  · exact h i hi

theorem two_edges_determine (hn : n ≤ 5) (t : Fin (n - 1)) :
    ∃ u : Fin (n - 1), ∀ p q : Path n,
      edgeAt p t = edgeAt q t → edgeAt p u = edgeAt q u → p = q := by
  obtain ⟨u, r, cover⟩ := cover_positions hn t
  refine ⟨u, fun p q ht hu => agree_except r ?_⟩
  intro i hir
  simp only [edgeAt, Prod.mk.injEq] at ht hu
  rcases cover i with h | h | h | h | h
  · rw [show i = ⟨t.val, by omega⟩ from Fin.ext h]; exact ht.1
  · rw [show i = ⟨t.val + 1, by omega⟩ from Fin.ext h]; exact ht.2.1
  · rw [show i = ⟨u.val, by omega⟩ from Fin.ext h]; exact hu.1
  · rw [show i = ⟨u.val + 1, by omega⟩ from Fin.ext h]; exact hu.2.1
  · exact (hir h).elim

/-- The corresponding pair entry reads off a single coefficient of g. -/
theorem read_coefficient (hn : n ≤ 5) (p : Path n) (t : Fin (n - 1))
    (c : Path n → F₂) :
    ∃ u : Fin (n - 1), (∑ q, c q • TP q) (edgeAt p t) (edgeAt p u) = c p := by
  obtain ⟨u, hu⟩ := two_edges_determine hn t
  refine ⟨u, ?_⟩
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · simp [TP]
  · intro q _ hq
    have hdis : edgeAt q t ≠ edgeAt p t ∨ edgeAt q u ≠ edgeAt p u :=
      not_and_or.mp fun h => hq (hu q p h.1 h.2)
    rcases hdis with ht | ht
    · have hz : T q (edgeAt p t) = 0 := ite_eq_right ht
      simp [TP, hz]
    · have hz : T q (edgeAt p u) = 0 := ite_eq_right ht
      simp [TP, hz]

theorem project_mem_small (hn : n ≤ 5) {g : Vector₂ n} {G : Graph n}
    (hg : g ∈ HP n) (hs : Supported G g) : P g ∈ H G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hg
  rw [map_sum]
  apply Submodule.sum_mem
  intro p _
  by_cases hp : Admits G p
  · rw [map_smul, P_TP]
    exact (H G).smul_mem _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · obtain ⟨t, ht⟩ := not_forall.mp hp
    obtain ⟨u, hu⟩ := read_coefficient hn p t c
    have hz : c p = 0 := hu.symm.trans (hs _ ht (edgeAt p u))
    simp [hz]

/-- A sufficient condition at *any* order: the projection lies in Hⁿ(G).
Uniqueness of the canonical coordinates rules out nonzero later coefficients. -/
theorem Filtration.Canonical.level_zero_of_project_mem {D : Filtration n}
    {B : Set (Path n)} {g gc : Vector₂ n} {A : Finset (Path n)}
    (hc : D.Canonical B) (hx : Expansion B g gc A) (hg : P g ∈ H D.G)
    {p : Path n} (hp : p ∈ A) : D.level p = 0 := by
  by_contra hn
  apply hc.independent.notMem_span (hx.in_basis hp)
  let V := Submodule.span F₂ (T '' (B \ {p}))
  have h0 : H D.G ≤ V := by
    rw [← D.graph_zero, ← hc.span_eq 0 (Nat.zero_le _)]
    apply Submodule.span_mono
    apply Set.image_mono
    rintro q ⟨hq, hq0⟩
    refine ⟨hq, ?_⟩
    rintro (rfl : q = p)
    exact hn (Nat.eq_zero_of_le_zero ((D.level_le_iff _ _).mpr hq0))
  have hsum : (∑ q ∈ A, T q) ∈ V := hx.project ▸ h0 hg
  have hrest : (∑ q ∈ A.erase p, T q) ∈ V := by
    apply Submodule.sum_mem
    intro q hq
    obtain ⟨hne, hqa⟩ := Finset.mem_erase.mp hq
    exact Submodule.subset_span ⟨q, ⟨hx.in_basis hqa, hne⟩, rfl⟩
  rw [← A.add_sum_erase T hp] at hsum
  exact (V.add_mem_iff_left hrest).mp hsum

theorem cancellation_of_le_five (hn : n ≤ 5) : Cancellation n := by
  intro D B g gc A hc hg hs hx m e hm _
  have hmem := project_mem_small hn hg hs
  rw [Filtration.tail_eq_component hs hx hm, Filtration.component, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hp
  have h0 := hc.level_zero_of_project_mem hx hmem ha
  exact (hm.bounds.1.ne (h0.symm.trans hl)).elim

end TimeGraph
