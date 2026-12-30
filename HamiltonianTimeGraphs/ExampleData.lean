module

public import HamiltonianTimeGraphs.Cancellation

/-!
# The order-six certificate

The digits of a path give its values at times 0,…,5. All finite decisions
in this file are checked by the Lean kernel.
-/

@[expose] public section

namespace TimeGraph.Six
noncomputable section

/-- A six-entry table is a permutation once the six values are distinct. -/
def perm (f : Fin 6 → Fin 6) (h : ∀ i j, f i = f j → i = j) : Path 6 :=
  Equiv.ofBijective f ⟨fun i j => h i j, Finite.surjective_of_injective (fun i j => h i j)⟩

def p123504 := perm ![1,2,3,5,0,4] (by decide +kernel)
def p423501 := perm ![4,2,3,5,0,1] (by decide +kernel)
def p423510 := perm ![4,2,3,5,1,0] (by decide +kernel)
def p324510 := perm ![3,2,4,5,1,0] (by decide +kernel)
def p524301 := perm ![5,2,4,3,0,1] (by decide +kernel)
def p124503 := perm ![1,2,4,5,0,3] (by decide +kernel)
def p124305 := perm ![1,2,4,3,0,5] (by decide +kernel)

def p324105 := perm ![3,2,4,1,0,5] (by decide +kernel)
def p324501 := perm ![3,2,4,5,0,1] (by decide +kernel)
def p325104 := perm ![3,2,5,1,0,4] (by decide +kernel)
def p423105 := perm ![4,2,3,1,0,5] (by decide +kernel)
def p425103 := perm ![4,2,5,1,0,3] (by decide +kernel)
def p523104 := perm ![5,2,3,1,0,4] (by decide +kernel)
def p524103 := perm ![5,2,4,1,0,3] (by decide +kernel)

/-- The 17 allowed edges, grouped by time. -/
def G : Graph 6 :=
  { (1,2,0), (3,2,0), (4,2,0), (5,2,0),
    (2,3,1), (2,5,1),
    (3,1,2), (4,1,2), (4,3,2), (4,5,2), (5,1,2),
    (3,0,3), (5,0,3),
    (0,1,4), (0,3,4), (0,4,4), (0,5,4) }

def e₁ : Edge 6 := (3,5,2)
def e₂ : Edge 6 := (1,0,4)
def e₃ : Edge 6 := (5,1,3)
def e₄ : Edge 6 := (2,4,1)

/-- All ten summands of the pair-incidence vector. -/
def Y : Finset (Path 6) :=
  {p124305, p124503, p324105, p324501, p325104, p423105, p425103, p523104, p524103, p524301}

def g : Vector₂ 6 := ∑ p ∈ Y, TP p

/-- These six basis paths will have coefficient one. -/
def A : Finset (Path 6) :=
  {p423501, p423510, p324510, p524301, p124503, p124305}

theorem g_mem : g ∈ HP 6 := (HP 6).sum_mem fun p _ => TP_mem p

/-- The only forbidden edges ever used by the ten paths are e₄ and (1,0,3). -/
private theorem small_support :
    ∀ p ∈ Y, Admits (insert e₄ (insert (1,0,3) G)) p := by decide +kernel

/-- At each exceptional edge, the *whole row* cancels. -/
theorem row_left : ∀ e', g e₄ e' = 0 := by decide +kernel
theorem row_right : ∀ e', g (1,0,3) e' = 0 := by decide +kernel

theorem g_supported : Supported G g := by
  intro e he e'
  by_cases hl : e = e₄
  · exact hl.symm ▸ row_left e'
  by_cases hr : e = (1,0,3)
  · exact hr.symm ▸ row_right e'
  have hm : e ∉ insert e₄ (insert (1,0,3) G) := by simp [hl, hr, he]
  rw [g, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  rw [TP, T_eq_zero_of_notMem (small_support p hp) hm, zero_mul]

theorem project : P g = ∑ p ∈ A, T p := by
  apply funext
  decide +kernel

/-- The projection is the indicator of just four edges. -/
theorem diagonal : ∀ e : Edge 6, P g e =
    if e ∈ ({(3,2,0), (5,2,0), (0,3,4), (0,5,4)} : Graph 6) then 1 else 0 := by
  decide +kernel

end
end TimeGraph.Six
