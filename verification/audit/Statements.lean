import Proof.GolayCensusConclusion
open Golay Phase2M.Coverage

example : Phase2M.Coverage.searchAt 9 17 = false := search9_17_eq_false
example : ¬ A50.Search 37 37 := Phase2M.closed_37
example (c : Circuit) (h : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c)) :
    38 ≤ (c.layers.map fun l => l.gates.length).sum := Golay.circuit_ge38 c h v
example (c : Circuit) (h : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c)) :
    38 ≤ (c.layers.map fun l => l.gates.length).sum := Golay.circuit_minimum_ge38 c h v
example (c : Circuit) (h : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {L : LabeledCore 28} : ¬ Tensor.Obtained (Tensor.finalRows c) L := Tensor.order28_excluded h v
example {V D} (m : Tensor.SignedMinimum V D) : 53 ≤ V.length := m.at_least_53
example : Packed.matrices.length = 99161 := Packed.census_count
example : Packed.remaining.length = 4740 := Packed.residual_count
example : Packed.Excluded Packed.remaining := Packed.remaining_excluded
example {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {V D} (m : Tensor.Minimum (Tensor.finalRows c) V D) :
    53 ≤ V.length := Tensor.minimum_size53 hc v m
example : Packed.remaining = Packed.discharged := Packed.discharge_order

/- Negative controls. No reference to the step being checked or to a future step.
   Reject the empty trace and omission of the third root, respectively. -/
open Phase2M.Coverage.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000
example : reject 0 1 1 (.live 0 0) = false := by decide +kernel
example : reject 0 1 2 (.live 0 0) = false := by decide +kernel
example : proofCheck block0000 451503663169937536 0x1041030820820801000000000000001000000000000000c0000000000000080000000000000080000000000000080000000000000080000000000000080000000000000000000000000000 10
    (block0000Steps.map fun s => {s with count := 0}) = false := by decide +kernel
example : proofCheck block4588 128093453687214208 0x000041041041040000041041041040041000041040000041000041040000041041000001000041041000001000041041000001000041000041040000041000000000000000000000000000 2
    (block4588Steps.take 2) = false := by decide +kernel

#check A50.Five.witness
#print axioms A50.Five.witness
#check A50.Six.witness
#print axioms A50.Six.witness
#check A50.below_five
#print axioms A50.below_five
#check A50.count_lower
#print axioms A50.count_lower
#check A50.finite_search
#print axioms A50.finite_search
#check A50.forty_two
#print axioms A50.forty_two
#check A50.stabilizes
#print axioms A50.stabilizes
#check A50.records_iff
#print axioms A50.records_iff
#check Bound.represent
#print axioms Bound.represent
#check Bound.prepare_frame
#print axioms Bound.prepare_frame
#check Bound.Short.start
#print axioms Bound.Short.start
#check Bound.Short.reduce
#print axioms Bound.Short.reduce
#check Bound.Check.impossible
#print axioms Bound.Check.impossible
#check Golay.HeptadTables.canonical_star_counts
#print axioms Golay.HeptadTables.canonical_star_counts
#check Golay.HeptadTables.star_discharge_ineq
#print axioms Golay.HeptadTables.star_discharge_ineq
#check Golay.LabeledCore.heptad_terminal_core_cnot_ge_36
#print axioms Golay.LabeledCore.heptad_terminal_core_cnot_ge_36
#check Golay.circuit_to_minimum_core
#print axioms Golay.circuit_to_minimum_core
#check Golay.circuit_minimum_stabilizer_network
#print axioms Golay.circuit_minimum_stabilizer_network
#check Golay.NetworkCapacity.realized
#print axioms Golay.NetworkCapacity.realized
#check Golay.NetworkCapacity.strong
#print axioms Golay.NetworkCapacity.strong
#check Golay.circuit_ge38
#print axioms Golay.circuit_ge38
#check Golay.circuit_minimum_ge38
#print axioms Golay.circuit_minimum_ge38
#check Golay.remaining_orders_after28
#print axioms Golay.remaining_orders_after28
#check Golay.order30_of_budget38
#print axioms Golay.order30_of_budget38
#check Golay.Tensor.circuit_network
#print axioms Golay.Tensor.circuit_network
#check Golay.Tensor.four_leg
#print axioms Golay.Tensor.four_leg
#check Golay.Tensor.isotropic_size
#print axioms Golay.Tensor.isotropic_size
#check Golay.Tensor.rank_bound
#print axioms Golay.Tensor.rank_bound
#check Golay.Tensor.minimize
#print axioms Golay.Tensor.minimize
#check Golay.Tensor.Minimum.handshake
#print axioms Golay.Tensor.Minimum.handshake
#check Golay.Tensor.Minimum.reduced
#print axioms Golay.Tensor.Minimum.reduced
#check Golay.Tensor.minimum_core
#print axioms Golay.Tensor.minimum_core
#check Golay.Tensor.Minimum.order26_impossible
#print axioms Golay.Tensor.Minimum.order26_impossible
#check Golay.Tensor.minimum_size
#print axioms Golay.Tensor.minimum_size
#check Golay.Tensor.label_network
#print axioms Golay.Tensor.label_network
#check Golay.Tensor.Minimum.signed
#print axioms Golay.Tensor.Minimum.signed
#check Golay.Tensor.order28_excluded
#print axioms Golay.Tensor.order28_excluded
#check Golay.Tensor.Minimum.order28_impossible
#print axioms Golay.Tensor.Minimum.order28_impossible
#check Golay.Tensor.minimum_size53
#print axioms Golay.Tensor.minimum_size53
#check Golay.Tensor.obtained_ge30
#print axioms Golay.Tensor.obtained_ge30
#check Golay.Tensor.signed_network_size53
#print axioms Golay.Tensor.signed_network_size53
#check Golay.Tensor.SignedMinimum.at_least_53
#print axioms Golay.Tensor.SignedMinimum.at_least_53
#check Phase2M.Components.physical37
#print axioms Phase2M.Components.physical37
#check Phase2M.Components.general_price
#print axioms Phase2M.Components.general_price
#check Phase2M.Components.Routed.expand_all
#print axioms Phase2M.Components.Routed.expand_all
#check Phase2M.Colors.route_interval
#print axioms Phase2M.Colors.route_interval
#check Phase2M.Ports.joint_floor
#print axioms Phase2M.Ports.joint_floor
#check Phase2M.Omission.rank_floor
#print axioms Phase2M.Omission.rank_floor
#check Phase2M.closed_37
#print axioms Phase2M.closed_37
#check Phase2M.both_routes38
#print axioms Phase2M.both_routes38
#check Phase2M.record_range
#print axioms Phase2M.record_range
#check Phase2M.Coverage.route_to_rank
#print axioms Phase2M.Coverage.route_to_rank
#check Phase2M.Coverage.all_paints
#print axioms Phase2M.Coverage.all_paints
#check Phase2M.Coverage.terminal
#print axioms Phase2M.Coverage.terminal
#check Phase2M.Coverage.extract
#print axioms Phase2M.Coverage.extract
#check Phase2M.Coverage.center
#print axioms Phase2M.Coverage.center
#check Phase2M.Coverage.label_all
#print axioms Phase2M.Coverage.label_all
#check Phase2M.Coverage.cube_of_forest
#print axioms Phase2M.Coverage.cube_of_forest
#check Phase2M.Coverage.diagram_model
#print axioms Phase2M.Coverage.diagram_model
#check Phase2M.Coverage.physical_model
#print axioms Phase2M.Coverage.physical_model
#check Phase2M.Coverage.minimum_model
#print axioms Phase2M.Coverage.minimum_model
#check Phase2M.Coverage.complete
#print axioms Phase2M.Coverage.complete
#check Phase2M.Coverage.search_iff
#print axioms Phase2M.Coverage.search_iff
#check Phase2M.Coverage.general_board
#print axioms Phase2M.Coverage.general_board
#check Phase2M.Coverage.general_branch
#print axioms Phase2M.Coverage.general_branch
#check Phase2M.Coverage.direct_case37
#print axioms Phase2M.Coverage.direct_case37
#check Phase2M.Coverage.order28_case
#print axioms Phase2M.Coverage.order28_case
#check Phase2M.Coverage.ge38_of_check
#print axioms Phase2M.Coverage.ge38_of_check
#check Phase2M.Coverage.order28_of_check
#print axioms Phase2M.Coverage.order28_of_check
#check Phase2M.Coverage.checked_table
#print axioms Phase2M.Coverage.checked_table
#check Phase2M.Coverage.limit_iff
#print axioms Phase2M.Coverage.limit_iff
#check Phase2M.Coverage.allowed_iff
#print axioms Phase2M.Coverage.allowed_iff
#check Phase2M.Coverage.degree_coverage
#print axioms Phase2M.Coverage.degree_coverage
#check Phase2M.Coverage.count_nine
#print axioms Phase2M.Coverage.count_nine
#check Phase2M.Coverage.count_ten
#print axioms Phase2M.Coverage.count_ten
#check Phase2M.Coverage.ordered_layout
#print axioms Phase2M.Coverage.ordered_layout
#check Phase2M.Coverage.search9_17_eq_false
#print axioms Phase2M.Coverage.search9_17_eq_false
#check Phase2M.Coverage.Packed.choice_cover
#print axioms Phase2M.Coverage.Packed.choice_cover
#check Phase2M.Coverage.Packed.scan_cover
#print axioms Phase2M.Coverage.Packed.scan_cover
#check Phase2M.Coverage.Packed.walk_cover
#print axioms Phase2M.Coverage.Packed.walk_cover
#check Phase2M.Coverage.Packed.run_cover
#print axioms Phase2M.Coverage.Packed.run_cover
#check Phase2M.Coverage.Packed.catalogue_ok
#print axioms Phase2M.Coverage.Packed.catalogue_ok
#check Phase2M.Coverage.Packed.census_count
#print axioms Phase2M.Coverage.Packed.census_count
#check Phase2M.Coverage.Packed.arm_sound
#print axioms Phase2M.Coverage.Packed.arm_sound
#check Phase2M.Coverage.Packed.remaining_ok
#print axioms Phase2M.Coverage.Packed.remaining_ok
#check Phase2M.Coverage.Packed.residual_count
#print axioms Phase2M.Coverage.Packed.residual_count
#check Phase2M.Coverage.Packed.crossRange_ok
#print axioms Phase2M.Coverage.Packed.crossRange_ok
#check Phase2M.Coverage.Packed.crossTest_ok
#print axioms Phase2M.Coverage.Packed.crossTest_ok
#check Phase2M.Coverage.Packed.cross_bound
#print axioms Phase2M.Coverage.Packed.cross_bound
#check Phase2M.Coverage.Packed.fastLibrary_ok
#print axioms Phase2M.Coverage.Packed.fastLibrary_ok
#check Phase2M.Coverage.Packed.center_coverage
#print axioms Phase2M.Coverage.Packed.center_coverage
#check Phase2M.Coverage.Packed.root_sound
#print axioms Phase2M.Coverage.Packed.root_sound
#check Phase2M.Coverage.Packed.divide_sound
#print axioms Phase2M.Coverage.Packed.divide_sound
#check Phase2M.Coverage.Packed.step_sound
#print axioms Phase2M.Coverage.Packed.step_sound
#check Phase2M.Coverage.Packed.trace_sound
#print axioms Phase2M.Coverage.Packed.trace_sound
#check Phase2M.Coverage.Packed.proof_sound
#print axioms Phase2M.Coverage.Packed.proof_sound
#check Phase2M.Coverage.Packed.overlap_sound
#print axioms Phase2M.Coverage.Packed.overlap_sound
#check Phase2M.Coverage.Packed.discharged_ok
#print axioms Phase2M.Coverage.Packed.discharged_ok
#check Phase2M.Coverage.Packed.discharge_order
#print axioms Phase2M.Coverage.Packed.discharge_order
#check Phase2M.Coverage.Packed.remaining_excluded
#print axioms Phase2M.Coverage.Packed.remaining_excluded
#check Phase2M.Coverage.Packed.residual_necessary
#print axioms Phase2M.Coverage.Packed.residual_necessary
#check Phase2M.Coverage.Packed.final_step
#print axioms Phase2M.Coverage.Packed.final_step
#check Phase2M.Coverage.Packed.census_iff
#print axioms Phase2M.Coverage.Packed.census_iff
#check Phase2M.Coverage.Packed.profile_codes
#print axioms Phase2M.Coverage.Packed.profile_codes
#check Phase2M.Coverage.Packed.visits
#print axioms Phase2M.Coverage.Packed.visits
#check Phase2M.Coverage.Packed.visits9
#print axioms Phase2M.Coverage.Packed.visits9
#check Phase2M.Coverage.Packed.visits10
#print axioms Phase2M.Coverage.Packed.visits10
#check Golay.eigen_target
#print axioms Golay.eigen_target
#check Golay.minimal_zero
#print axioms Golay.minimal_zero
#check Golay.NetworkCapacity.outside_code
#print axioms Golay.NetworkCapacity.outside_code
#check Golay.Tensor.touched
#print axioms Golay.Tensor.touched
#check Golay.Tensor.socket
#print axioms Golay.Tensor.socket
#check Golay.Tensor.signed_contraction
#print axioms Golay.Tensor.signed_contraction
#check Bound.terminal_cut
#print axioms Bound.terminal_cut
#check Bound.Short.restrict
#print axioms Bound.Short.restrict
#check Bound.Short.capacity
#print axioms Bound.Short.capacity
#check Phase2M.Ports.pivot_cover
#print axioms Phase2M.Ports.pivot_cover
#check Phase2M.Ports.pivot_bound
#print axioms Phase2M.Ports.pivot_bound
#check Phase2M.Ports.pivot_cost
#print axioms Phase2M.Ports.pivot_cost
#check Phase2M.Ports.two_dual
#print axioms Phase2M.Ports.two_dual
#check Phase2M.Ports.pin_one
#print axioms Phase2M.Ports.pin_one
#check Phase2M.Components.budget37_routed
#print axioms Phase2M.Components.budget37_routed
#check Phase2M.Coverage.Packed.cross_four
#print axioms Phase2M.Coverage.Packed.cross_four
#check Phase2M.Coverage.Packed.cross_split
#print axioms Phase2M.Coverage.Packed.cross_split
#check Phase2M.Coverage.Packed.cross_entries
#print axioms Phase2M.Coverage.Packed.cross_entries
#check Phase2M.Coverage.Packed.library_ok
#print axioms Phase2M.Coverage.Packed.library_ok
#check Golay.NetworkCapacity.impossible36
#print axioms Golay.NetworkCapacity.impossible36
#check A50.Five.correct
#print axioms A50.Five.correct
#check Phase2M.Coverage.Packed.prefer_laws
#print axioms Phase2M.Coverage.Packed.prefer_laws
#check Bound.Check.sound
#print axioms Bound.Check.sound
#check Golay.LabeledCore.core_vertices_ge_25
#print axioms Golay.LabeledCore.core_vertices_ge_25
#check Phase2M.Ports.dual_self_orthogonal
#print axioms Phase2M.Ports.dual_self_orthogonal
#check Phase2M.Coverage.Packed.branch_laws
#print axioms Phase2M.Coverage.Packed.branch_laws
#check Phase2M.Coverage.Packed.root_laws
#print axioms Phase2M.Coverage.Packed.root_laws
#check Phase2M.Coverage.Packed.represent_actual
#print axioms Phase2M.Coverage.Packed.represent_actual
