module

public import HamiltonianTimeGraphs.Basic

/-! # Enumerating the complement and grouping paths by their first appearance -/

@[expose] public section

namespace TimeGraph

/-- The whole complement is listed, exactly once. -/
structure Filtration (n : ℕ) where
  G : Graph n
  order : List (Edge n)
  nodup : order.Nodup
  missing : ∀ e, e ∈ order ↔ e ∉ G

namespace Filtration

variable {n : ℕ}

/-- Complete any valid initial segment of the enumeration. -/
noncomputable def startingWith (G : Graph n) (pre : List (Edge n)) (h : pre.Nodup)
    (hf : ∀ e ∈ pre, e ∉ G) : Filtration n where
  G := G
  order := pre ++ (Finset.univ \ (G ∪ pre.toFinset)).toList
  nodup := by
    refine List.nodup_append.mpr ⟨h, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst b
    simp [ha] at hb
  missing := by
    intro e
    by_cases he : e ∈ pre
    · simp [he, hf e he]
    · simp [he]

variable (D : Filtration n)

abbrev k := D.order.length

/-- `graph i` is Gᵢ. In particular `graph 0 = G`. -/
def graph (i : ℕ) : Graph n := D.G ∪ (D.order.take i).toFinset

@[simp] theorem graph_zero : D.graph 0 = D.G := by simp [graph]

theorem graph_mono : Monotone D.graph := by
  intro i j hij e he
  simp only [graph, Finset.mem_union, List.mem_toFinset, List.mem_take_iff_getElem] at he ⊢
  rcases he with h | ⟨l, hl, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨l, by omega, rfl⟩

@[simp] theorem graph_last : D.graph D.k = Finset.univ := by
  ext e
  simp [k, graph, D.missing, Classical.em]

/-- A proof of `D.Step m e` identifies the edge eₘ (one-based). -/
def Step (m : ℕ) (e : Edge n) : Prop :=
  ∃ (i : ℕ) (hi : i < D.k), m = i + 1 ∧ e = D.order[i]

variable {D} {m : ℕ} {e : Edge n}

theorem Step.bounds (h : D.Step m e) : 0 < m ∧ m ≤ D.k := by
  obtain ⟨i, hi, rfl, _⟩ := h
  omega

theorem Step.missing (h : D.Step m e) : e ∉ D.G := by
  obtain ⟨i, hi, _, rfl⟩ := h
  exact (D.missing _).mp (List.getElem_mem hi)

theorem Step.absent (h : D.Step m e) {i : ℕ} (hi : i < m) : e ∉ D.graph i := by
  have hG := h.missing
  obtain ⟨j, hj, rfl, rfl⟩ := h
  simp only [graph, Finset.mem_union, List.mem_toFinset, List.mem_take_iff_getElem]
  rintro (he | ⟨l, hl, he⟩)
  · exact hG he
  · have := D.nodup.getElem_inj_iff.mp he
    omega

theorem Step.graph_eq (h : D.Step m e) : D.graph m = insert e (D.graph (m - 1)) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  ext x
  simp only [graph, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_union,
    List.mem_toFinset, List.take_succ_eq_append_getElem hi, List.mem_append,
    List.mem_singleton]
  grind

variable (D)

/-- All permutations admitted by stage `i`. -/
def paths (i : ℕ) : Set (Path n) := {p | Admits (D.graph i) p}

theorem paths_mono : Monotone D.paths :=
  fun _ _ hij _ hp => Admits.mono hp (D.graph_mono hij)

@[simp] theorem paths_last : D.paths D.k = Set.univ := by
  ext p
  simp [paths, Admits]

theorem eventually_admitted (p : Path n) : ∃ i, Admits (D.graph i) p :=
  ⟨D.k, by simp [Admits]⟩

/-- The block number of a path, independent of any choice of basis. -/
noncomputable def level (p : Path n) : ℕ := Nat.find (D.eventually_admitted p)

theorem level_le_iff (p : Path n) (i : ℕ) :
    D.level p ≤ i ↔ Admits (D.graph i) p :=
  ⟨fun h => (Nat.find_spec (D.eventually_admitted p) : Admits _ p).mono
    (D.graph_mono h), Nat.find_min' (D.eventually_admitted p)⟩

theorem level_le (p : Path n) : D.level p ≤ D.k := by
  rw [level_le_iff]
  simp [Admits]

theorem level_succ_iff (p : Path n) (i : ℕ) :
    D.level p = i + 1 ↔ Admits (D.graph (i + 1)) p ∧ ¬ Admits (D.graph i) p := by
  rw [← level_le_iff, ← level_le_iff]
  omega

variable {D} {p : Path n}

theorem Step.earlier (h : D.Step m e) (hp : D.level p < m) : T p e = 0 :=
  T_eq_zero_of_notMem ((D.level_le_iff p _).mp le_rfl) (h.absent hp)

/-- In particular, every basis path in a positive block uses that block's edge. -/
theorem Step.incident (h : D.Step m e) (hp : D.level p = m) : T p e = 1 := by
  have hpos := h.bounds.1
  have hmem := (D.level_le_iff p m).mp hp.le
  rw [h.graph_eq] at hmem
  by_cases he : edgeAt p e.2.2 = e
  · exact ite_eq_left he
  · have hprev : Admits (D.graph (m - 1)) p := by
      intro t
      rcases Finset.mem_insert.mp (hmem t) with ht | ht
      · have ht' : t = e.2.2 := congrArg (fun a : Edge n => a.2.2) ht
        exact (he (ht' ▸ ht)).elim
      · exact ht
    have := (D.level_le_iff p _).mpr hprev
    omega

end Filtration
end TimeGraph
