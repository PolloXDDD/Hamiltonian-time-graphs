module

public import HamiltonianTimeGraphs.ExampleData

@[expose] public section

namespace TimeGraph.Six

def G₁ := insert e₁ G
def G₂ := insert e₂ G₁
def G₃ := insert e₃ G₂
def G₄ := insert e₄ G₃

set_option synthInstance.maxSize 512 in
private theorem admissibleTables :
    ∀ a b : Fin 6, (a,b,0) ∈ G₃ →
    ∀ c : Fin 6, (b,c,1) ∈ G₃ →
    ∀ d : Fin 6, (c,d,2) ∈ G₃ →
    ∀ e : Fin 6, (d,e,3) ∈ G₃ →
    ∀ f : Fin 6, (e,f,4) ∈ G₃ → [a,b,c,d,e,f].Nodup →
    (∀ i, ![a,b,c,d,e,f] i = p123504 i) ∨ (∀ i, ![a,b,c,d,e,f] i = p423501 i) ∨ (∀ i, ![a,b,c,d,e,f] i = p423510 i) := by
  decide +kernel

theorem paths_three {p : Path 6} (hp : Admits G₃ p) :
    p = p123504 ∨ p = p423501 ∨ p = p423510 := by
  have hnd : [p 0, p 1, p 2, p 3, p 4, p 5].Nodup :=
    List.Nodup.map p.injective (by decide : ([0,1,2,3,4,5] : List (Fin 6)).Nodup)
  have he : ![p 0, p 1, p 2, p 3, p 4, p 5] = ⇑p := by funext i; fin_cases i <;> rfl
  have h := admissibleTables (p 0) (p 1) (hp 0) (p 2) (hp 1) (p 3) (hp 2)
    (p 4) (hp 3) (p 5) (hp 4) hnd
  rw [Equiv.ext_iff, Equiv.ext_iff (g := p423501), Equiv.ext_iff (g := p423510)]
  simpa only [he] using h

/-- The original graph has no admissible permutation. -/
theorem no_path (p : Path 6) : ¬ Admits G p := by
  intro hp
  have h3 : Admits G₃ p := hp.mono (by decide +kernel)
  rcases paths_three h3 with rfl | rfl | rfl <;> exact (by decide +kernel : ¬ Admits G _) hp

/-- The seven paths to keep when extending the basis. They are listed in
reverse insertion order, so the last entry is chosen first. -/
noncomputable def seed : Set (Path 6) :=
  {p124305, p124503, p524301, p324510, p423510, p423501, p123504}

theorem seed_independent : LinearIndepOn F₂ T seed := by
  unfold seed
  refine insert_of_pivot (0,5,4) ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton]; decide +kernel
  refine insert_of_pivot (0,3,4) ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton]; decide +kernel
  refine insert_of_pivot (5,2,0) ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton]; decide +kernel
  refine insert_of_pivot (3,2,0) ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton]; decide +kernel
  refine insert_of_pivot e₃ ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton]; decide +kernel
  refine insert_of_pivot (0,1,4) ?_ ?_ ?_
  · decide +kernel
  · simp only [Set.forall_mem_singleton]; decide +kernel
  apply LinearIndepOn.singleton
  intro hz
  have h : T p123504 e₁ = 1 := by decide +kernel
  rw [hz] at h
  exact zero_ne_one h

theorem A_subset_seed : (A : Set (Path 6)) ⊆ seed := by
  intro p hp
  simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [seed, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- No choice concerning the order of any subsequent edges is needed. -/
structure Starts (D : Filtration 6) : Prop where
  base : D.G = G
  first : D.Step 1 e₁
  second : D.Step 2 e₂
  third : D.Step 3 e₃
  fourth : D.Step 4 e₄

theorem exists_starts : ∃ D, Starts D := by
  let pre := [e₁, e₂, e₃, e₄]
  have hn : pre.Nodup := by decide +kernel
  have hf : ∀ e ∈ pre, e ∉ G := by decide +kernel
  let D := Filtration.startingWith G pre hn hf
  have hk : 4 ≤ D.k := by simp [D, Filtration.k, Filtration.startingWith, pre]
  exact ⟨D, rfl, ⟨0, by omega, rfl, rfl⟩, ⟨1, by omega, rfl, rfl⟩,
    ⟨2, by omega, rfl, rfl⟩, ⟨3, hk, rfl, rfl⟩⟩

namespace Starts

variable {D : Filtration 6} (h : Starts D)
include h

theorem graph1 : D.graph 1 = G₁ := by rw [h.first.graph_eq, Nat.sub_self, D.graph_zero, h.base]; rfl
theorem graph2 : D.graph 2 = G₂ := by rw [h.second.graph_eq, show 2 - 1 = 1 from rfl, h.graph1]; rfl
theorem graph3 : D.graph 3 = G₃ := by rw [h.third.graph_eq, show 3 - 1 = 2 from rfl, h.graph2]; rfl
theorem graph4 : D.graph 4 = G₄ := by rw [h.fourth.graph_eq, show 4 - 1 = 3 from rfl, h.graph3]; rfl

theorem canonical : ∃ B, D.Canonical B ∧ seed ⊆ B := by
  apply Filtration.complete_of_contains_earlier h.fourth.bounds.2 seed_independent
  · simp only [seed, Set.insert_subset_iff, Set.singleton_subset_iff,
      Filtration.paths, Set.mem_ofPred_eq, h.graph4]
    decide +kernel
  · intro i hi p hp
    have h3 : Admits (D.graph 3) p := D.paths_mono (show i ≤ 3 by omega) hp
    rw [h.graph3] at h3
    rcases paths_three h3 with rfl | rfl | rfl <;> simp [seed]

end Starts
end TimeGraph.Six
