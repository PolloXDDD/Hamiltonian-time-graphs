module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Hamiltonian time graphs over the field of two elements

We use zero-based *vertex labels and times*, and number the missing edges from
one, as in sections 3–4 of Malay Dutta, arXiv:0812.3214v2. Edges are triples
(source, target, time). No permutation uses a loop.
-/

@[expose] public section

namespace TimeGraph

abbrev F₂ := ZMod 2
abbrev Edge (n : ℕ) := Fin n × Fin n × Fin (n - 1)
abbrev Path (n : ℕ) := Equiv.Perm (Fin n)
abbrev Graph (n : ℕ) := Finset (Edge n)
abbrev Vector₁ (n : ℕ) := Edge n → F₂
abbrev Vector₂ (n : ℕ) := Edge n → Edge n → F₂

variable {n : ℕ}

/-- The unique edge traversed at time `t`. -/
def edgeAt (p : Path n) (t : Fin (n - 1)) : Edge n :=
  (p ⟨t.val, by omega⟩, p ⟨t.val + 1, by omega⟩, t)

/-- A path is admitted precisely when all its edges belong to the graph. -/
def Admits (G : Graph n) (p : Path n) : Prop :=
  ∀ t, edgeAt p t ∈ G

instance (G : Graph n) (p : Path n) : Decidable (Admits G p) := by
  unfold Admits
  infer_instance

theorem Admits.mono {G D : Graph n} {p : Path n}
    (h : Admits G p) (hGD : G ⊆ D) : Admits D p :=
  fun t => hGD (h t)

/-- The incidence vector `Tⁿ(p)`. -/
def T (p : Path n) (e : Edge n) : F₂ :=
  if edgeAt p e.2.2 = e then 1 else 0

@[simp] theorem T_edgeAt (p : Path n) (t : Fin (n - 1)) : T p (edgeAt p t) = 1 :=
  ite_eq_left rfl

theorem T_eq_zero_of_notMem {G : Graph n} {p : Path n} {e : Edge n}
    (h : Admits G p) (he : e ∉ G) : T p e = 0 := by
  unfold T
  apply ite_eq_right
  intro heq
  exact he (heq ▸ h e.2.2)

/-- The pair-incidence vector `Tₚⁿ(p)`. -/
def TP (p : Path n) (e e' : Edge n) : F₂ :=
  T p e * T p e'

/-- Diagonal projection. -/
def P : Vector₂ n →ₗ[F₂] Vector₁ n where
  toFun g e := g e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem P_apply (g : Vector₂ n) (e : Edge n) : P g e = g e e := rfl

@[simp] theorem P_TP (p : Path n) : P (TP p) = T p := by
  funext e
  simp [TP, T]

/-- The span of the paths in `G`. Taking the complete graph gives `Hⁿ`. -/
def H (G : Graph n) : Submodule F₂ (Vector₁ n) :=
  Submodule.span F₂ (T '' {p | Admits G p})

/-- The whole pair-incidence space, with no support restriction. -/
def HP (n : ℕ) : Submodule F₂ (Vector₂ n) :=
  Submodule.span F₂ (Set.range TP)

theorem TP_mem (p : Path n) : TP p ∈ HP n :=
  Submodule.subset_span (Set.mem_range_self p)

/-- Vanishing of every entry in every forbidden row, including off the diagonal. -/
def Supported (G : Graph n) (g : Vector₂ n) : Prop :=
  ∀ e, e ∉ G → ∀ e', g e e' = 0

/-- The paper's value `v` is this linear functional at time zero. -/
def valueAt (t : Fin (n - 1)) : Vector₁ n →ₗ[F₂] F₂ :=
  ∑ i : Fin n, ∑ j : Fin n, LinearMap.proj (R := F₂) (φ := fun _ : Edge n => F₂) (i, j, t)

@[simp] theorem valueAt_T (t : Fin (n - 1)) (p : Path n) : valueAt t (T p) = 1 := by
  let a := p ⟨t.val, by omega⟩
  let b := p ⟨t.val + 1, by omega⟩
  simp only [valueAt, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · exact T_edgeAt p t
    · intro j _ hj
      exact ite_eq_right fun h => hj (congrArg (fun e : Edge n => e.2.1) h).symm
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right fun h => hi (congrArg Prod.fst h).symm

end TimeGraph
