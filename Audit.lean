import HamiltonianTimeGraphs

/-! Run `lake env lean Audit.lean` after building the project. -/

#check TimeGraph.cancellation_iff
#check TimeGraph.Filtration.theorem8
#check TimeGraph.Filtration.tail_eq_component
#check TimeGraph.Six.Starts.witness
#check TimeGraph.Six.Starts.tail_one
#check TimeGraph.Six.Starts.tail_three
#check TimeGraph.Six.Starts.other_basis

#print axioms TimeGraph.cancellation_iff
#print axioms TimeGraph.Filtration.theorem8
#print axioms TimeGraph.not_cancellation_six
#print axioms TimeGraph.Six.Starts.tail_three
#print axioms TimeGraph.Six.Starts.other_basis
#print axioms TimeGraph.Six.Starts.last_block
#print axioms TimeGraph.Six.closed_term
#print axioms TimeGraph.Six.no_path
#print axioms TimeGraph.Six.diagonal
