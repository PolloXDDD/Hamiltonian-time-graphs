module

public import HamiltonianTimeGraphs.Cancellation
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Adding a compulsory first vertex

Prepend vertex 0, increasing the old vertex labels and times by one.
A new initial edge depends only on the source of the old first edge.
Consequently the construction acts linearly on incidence vectors and on
pair-incidence vectors. In this module the old order is n + 2, so the
old first edge always exists.
-/

@[expose] public section

namespace TimeGraph.Pad

variable {n : ℕ}

def path (p : Path n) : Path (n + 1) := Equiv.Perm.decomposeFin.symm (0, p)

@[simp] theorem path_zero (p : Path n) : path p 0 = 0 := by simp [path]

@[simp] theorem path_succ (p : Path n) (i : Fin n) : path p i.succ = (p i).succ := by
  simp [path]

theorem path_injective : Function.Injective (path (n := n)) := by
  intro p q h
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective h)

theorem path_of_zero {q : Path (n + 1)} (hq : q 0 = 0) : ∃ p, path p = q := by
  obtain ⟨⟨a, p⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective q
  rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hq
  exact ⟨p, by subst a; rfl⟩

def shift (e : Edge (n + 2)) : Edge (n + 3) := (e.1.succ, e.2.1.succ, e.2.2.succ)
def first (a : Fin (n + 2)) : Edge (n + 3) := (0, a.succ, (0 : Fin (n + 2)))

theorem shift_injective : Function.Injective (shift (n := n)) := by
  rintro ⟨a,b,t⟩ ⟨c,d,u⟩
  simp [shift]

@[simp] theorem edge_zero (p : Path (n + 2)) :
    edgeAt (path p) (0 : Fin (n + 2)) = first (p 0) := by
  change (path p 0, path p (0 : Fin (n + 2)).succ, (0 : Fin (n + 2))) = _
  rw [path_zero, path_succ]
  rfl

@[simp] theorem edge_succ (p : Path (n + 2)) (t : Fin (n + 1)) :
    edgeAt (path p) t.succ = shift (edgeAt p t) := by
  change (path p (⟨t.val, by omega⟩ : Fin (n + 2)).succ,
    path p (⟨t.val + 1, by omega⟩ : Fin (n + 2)).succ, t.succ) = _
  rw [path_succ, path_succ]
  rfl

@[simp] theorem T_shift (p : Path (n + 2)) (e : Edge (n + 2)) :
    T (path p) (shift e) = T p e := by
  unfold T
  change (if edgeAt (path p) e.2.2.succ = shift e then _ else _) = _
  simp only [edge_succ, shift_injective.eq_iff]

/-- All first edges are available. After them only shifted old edges are allowed. -/
def graph (G : Graph (n + 2)) : Graph (n + 3) :=
  G.image shift ∪ Finset.univ.image first

@[simp] theorem first_mem (a : Fin (n + 2)) (G : Graph (n + 2)) :
    first a ∈ graph G :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem first (Finset.mem_univ a))

@[simp] theorem shift_mem (e : Edge (n + 2)) (G : Graph (n + 2)) :
    shift e ∈ graph G ↔ e ∈ G := by
  rw [graph, Finset.mem_union, shift_injective.mem_finset_image]
  simp [first, shift, eq_comm]

@[simp] theorem admits_path (p : Path (n + 2)) (G : Graph (n + 2)) :
    Admits (graph G) (path p) ↔ Admits G p := by
  constructor
  · intro h t
    simpa only [edge_succ, shift_mem] using h t.succ
  · intro h t
    refine Fin.cases ?_ (fun u => ?_) t
    · rw [edge_zero]; exact first_mem _ _
    · rw [edge_succ, shift_mem]; exact h u

theorem admitted_iff {G : Graph (n + 2)} {q : Path (n + 3)} :
    Admits (graph G) q ↔ ∃ p, Admits G p ∧ path p = q := by
  constructor
  · intro h
    have hz : q 0 = 0 := by
      rcases Finset.mem_union.mp (h (0 : Fin (n + 2))) with hshift | hfirst
      · obtain ⟨e, _, he⟩ := Finset.mem_image.mp hshift
        exact (Fin.succ_ne_zero e.2.2 (congrArg (fun a => a.2.2) he)).elim
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hfirst
        exact (congrArg Prod.fst ha).symm
    obtain ⟨p, rfl⟩ := path_of_zero hz
    exact ⟨p, (admits_path p G).mp h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (admits_path p G).mpr hp

/-- An edge at new time 0 or 1 is determined by the old edge at time 0. -/
def oldTime : Fin (n + 2) → Fin (n + 1) := Fin.cases 0 id

def newEdge (d : Edge (n + 2)) : Fin (n + 2) → Edge (n + 3) :=
  Fin.cases (first d.1) (fun _ => shift d)

theorem at_new_time (p : Path (n + 2)) (t : Fin (n + 2)) :
    edgeAt (path p) t = newEdge (edgeAt p (oldTime t)) t := by
  refine Fin.cases ?_ (fun u => ?_) t
  · exact edge_zero p
  · exact edge_succ p u

/-- The old edges whose occurrence implies occurrence of the specified new edge. -/
def sources (e : Edge (n + 3)) : Finset (Edge (n + 2)) :=
  Finset.univ.filter fun d => d.2.2 = oldTime e.2.2 ∧ newEdge d e.2.2 = e

theorem mem_sources {e : Edge (n + 3)} {d : Edge (n + 2)} :
    d ∈ sources e ↔ d.2.2 = oldTime e.2.2 ∧ newEdge d e.2.2 = e := by
  simp [sources]

theorem sources_outside {G : Graph (n + 2)} {e : Edge (n + 3)}
    (he : e ∉ graph G) {d : Edge (n + 2)} (hd : d ∈ sources e) : d ∉ G := by
  intro hm
  have hh : ∀ t, newEdge d t ∈ graph G := by
    intro t
    exact Fin.cases (first_mem d.1 G) (fun _ => (shift_mem d G).mpr hm) t
  exact he ((mem_sources.mp hd).2 ▸ hh e.2.2)

/-- A linear map on edge vectors. -/
def vector : Vector₁ (n + 2) →ₗ[F₂] Vector₁ (n + 3) where
  toFun v e := ∑ d ∈ sources e, v d
  map_add' v w := by funext e; simp [Finset.sum_add_distrib]
  map_smul' a v := by funext e; simp [Finset.mul_sum]

@[simp] theorem vector_T (p : Path (n + 2)) : vector (T p) = T (path p) := by
  funext e
  calc
    _ = ∑ d ∈ sources e, if edgeAt p (oldTime e.2.2) = d then (1 : F₂) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold T
      rw [(mem_sources.mp hd).1]
    _ = _ := by
      rw [Finset.sum_ite_eq]
      simp only [mem_sources, show (edgeAt p (oldTime e.2.2)).2.2 = oldTime e.2.2 from rfl,
        true_and, ← at_new_time, T]

/-- Apply the same map to each of the two indices. -/
def pair : Vector₂ (n + 2) →ₗ[F₂] Vector₂ (n + 3) where
  toFun g e e' := ∑ d ∈ sources e, ∑ d' ∈ sources e', g d d'
  map_add' g h := by funext e e'; simp [Finset.sum_add_distrib]
  map_smul' a g := by funext e e'; simp [Finset.mul_sum]

@[simp] theorem pair_TP (p : Path (n + 2)) : pair (TP p) = TP (path p) := by
  funext e e'
  unfold TP
  rw [← vector_T]
  change (∑ d ∈ sources e, ∑ d' ∈ sources e', T p d * T p d') =
    (∑ d ∈ sources e, T p d) * ∑ d' ∈ sources e', T p d'
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem pair_supported {G : Graph (n + 2)} {g : Vector₂ (n + 2)} (hs : Supported G g) :
    Supported (graph G) (pair g) := by
  intro e he e'
  apply Finset.sum_eq_zero
  intro d hd
  exact Finset.sum_eq_zero fun d' _ => hs d (sources_outside he hd) d'

theorem pair_mem {g : Vector₂ (n + 2)} (hg : g ∈ HP (n + 2)) :
    pair g ∈ HP (n + 3) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hg
  rw [map_sum]
  apply Submodule.sum_mem
  intro p _
  rw [map_smul, pair_TP]
  exact (HP _).smul_mem _ (TP_mem _)

/-- Diagonal projection commutes with padding on the pair-incidence span. -/
theorem project_pair {g : Vector₂ (n + 2)} (hg : g ∈ HP (n + 2)) :
    P (pair g) = vector (P g) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hg
  simp only [map_sum, map_smul, pair_TP, P_TP, vector_T]

end TimeGraph.Pad
