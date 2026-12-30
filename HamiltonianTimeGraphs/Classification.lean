module

public import HamiltonianTimeGraphs.Small
public import HamiltonianTimeGraphs.Counterexample
public import HamiltonianTimeGraphs.PaddingBasis

/-! # Exact range of validity of strict-tail cancellation -/

public section

namespace TimeGraph

theorem not_cancellation_of_six_le {n : ℕ} (hn : 6 ≤ n) : ¬ Cancellation n := by
  induction n, hn using Nat.le_induction with
  | base => exact not_cancellation_six
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact fun hc => ih (Pad.cancellation_down hc)

/-- For all time graphs, complement enumerations and canonical bases of
order n, the strict tail vanishes exactly in orders at most five. -/
theorem cancellation_iff (n : ℕ) : Cancellation n ↔ n ≤ 5 := by
  refine ⟨fun hc => ?_, cancellation_of_le_five⟩
  by_contra hn
  exact not_cancellation_of_six_le (by omega : 6 ≤ n) hc

end TimeGraph
