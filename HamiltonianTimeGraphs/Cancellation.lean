module

public import HamiltonianTimeGraphs.Basis

/-!
# What follows from support

Over F₂ we store the coefficients by their support: a permutation is in `A`
if and only if its coefficient is one. The closed term need not be supported
on the graph. Theorem 8 yields an *equality* of the two summands.
-/

@[expose] public section

namespace TimeGraph

variable {n : ℕ} {B : Set (Path n)} {g gc : Vector₂ n} {A : Finset (Path n)}

/-- A decomposition of the form in Theorem 7, using only the basis paths. -/
structure Expansion (B : Set (Path n)) (g gc : Vector₂ n) (A : Finset (Path n)) : Prop where
  in_basis : (A : Set (Path n)) ⊆ B
  mem : gc ∈ HP n
  closed : P gc = 0
  eq : g = gc + ∑ p ∈ A, TP p

theorem Expansion.project (h : Expansion B g gc A) : P g = ∑ p ∈ A, T p := by
  rw [h.eq, map_add, h.closed, zero_add, map_sum]
  simp

/-- A diagonal identity suffices to reconstruct the full closed term. -/
theorem expansion_of_project (hB : (A : Set (Path n)) ⊆ B)
    (hg : g ∈ HP n) (hP : P g = ∑ p ∈ A, T p) :
    Expansion B g (g - ∑ p ∈ A, TP p) A where
  in_basis := hB
  mem := (HP n).sub_mem hg ((HP n).sum_mem fun p _ => TP_mem p)
  closed := by rw [map_sub, map_sum, hP]; simp
  eq := (sub_add_cancel _ _).symm

namespace Filtration

/-- The vector f⁽ⁱ⁾, with no contribution from the coefficients equal to zero. -/
noncomputable def component (D : Filtration n) (A : Finset (Path n)) (i : ℕ) : Vector₁ n :=
  ∑ p ∈ A with D.level p = i, T p

/-- The sum at a positive stage can be computed using two finite graphs. -/
theorem component_succ (D : Filtration n) (A : Finset (Path n)) (i : ℕ) :
    D.component A (i + 1) =
      ∑ p ∈ A with Admits (D.graph (i + 1)) p ∧ ¬ Admits (D.graph i) p, T p := by
  unfold component
  congr 1
  exact Finset.filter_congr fun p _ => D.level_succ_iff p i

variable {D : Filtration n} {m : ℕ} {e : Edge n}

/-- Theorem 5 applied to a positive block. -/
theorem Step.value_component (h : D.Step m e) (A : Finset (Path n)) (t : Fin (n - 1)) :
    valueAt t (D.component A m) = D.component A m e := by
  unfold component
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [valueAt_T, h.incident (Finset.mem_filter.mp hp).2]

/-- No block strictly before m can use eₘ. -/
theorem Step.earlier_component (h : D.Step m e) (A : Finset (Path n)) {j : ℕ}
    (hj : j < m) : D.component A j e = 0 := by
  rw [component, Finset.sum_apply]
  exact Finset.sum_eq_zero fun p hp => h.earlier ((Finset.mem_filter.mp hp).2.trans_lt hj)

/-- Dutta, Theorem 8. The off-diagonal entries of the support condition are
not required in this implication. -/
theorem theorem8 (hs : Supported D.G g) (hx : Expansion B g gc A) (h : D.Step m e) :
    ∑ i ∈ Finset.Icc m D.k, D.component A i e = 0 := by
  calc
    _ = P g e := by
      rw [hx.project, Finset.sum_apply]
      simp only [component, Finset.sum_apply, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_ite_eq]
      by_cases hl : m ≤ D.level p
      · simp [hl, D.level_le p]
      · simp [h.earlier (lt_of_not_ge hl)]
    _ = 0 := hs e h.missing e

/-- The strict tail is exactly the diagonal block, since we are in F₂. -/
theorem tail_eq_component (hs : Supported D.G g) (hx : Expansion B g gc A) (h : D.Step m e) :
    ∑ i ∈ Finset.Ioc m D.k, D.component A i e = D.component A m e := by
  have hz := theorem8 hs hx h
  rw [Finset.Icc_eq_cons_Ioc h.bounds.2, Finset.sum_cons] at hz
  exact (eq_neg_of_add_eq_zero_right hz).trans (ZModModule.neg_eq_self _)

end Filtration

/-- Conjecture 1 of arXiv:0812.3214v2 at order n. -/
def Cancellation (n : ℕ) : Prop :=
  ∀ (D : Filtration n) (B : Set (Path n)) (g gc : Vector₂ n) (A : Finset (Path n)),
    D.Canonical B → g ∈ HP n → Supported D.G g → Expansion B g gc A →
    ∀ m e, D.Step m e → m < D.k → ∑ i ∈ Finset.Ioc m D.k, D.component A i e = 0

end TimeGraph
