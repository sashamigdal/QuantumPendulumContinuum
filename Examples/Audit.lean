module

import Spherical

/-!
# Axiom audit for the spherical proof

This file imports only the concrete library. Each query should report
propext, Classical.choice and Quot.sound.
-/

#print axioms Pendulum.Spherical.continuum_limit
#print axioms Pendulum.Spherical.continuum_uniform
#print axioms Pendulum.Spherical.block_limit
#print axioms Pendulum.Spherical.block_hs
#print axioms Pendulum.Spherical.arc_tail
#print axioms Pendulum.Spherical.normalization
#print axioms Pendulum.Spherical.rotor_series
#print axioms Pendulum.Spherical.rotor_add
#print axioms Pendulum.Spherical.rotor_generator
#print axioms Pendulum.Spherical.rotor_contraction
#print axioms Pendulum.Spherical.rotor_continuous
#print axioms Pendulum.Spherical.rotor_duhamel
#print axioms Pendulum.Spherical.rotor_unique
#print axioms Pendulum.Spherical.rotor_hs
#print axioms Pendulum.Spherical.rotor_trace_summable
#print axioms Pendulum.Spherical.potential_nonpos
#print axioms Pendulum.Spherical.potential_norm
#print axioms Pendulum.Spherical.quotient_limit
#print axioms Pendulum.Spherical.pair_smoothing
#print axioms Pendulum.Spherical.p_generator
#print axioms Pendulum.Spherical.p_high_gap
#print axioms Pendulum.Spherical.p_high_decay
#print axioms Pendulum.Spherical.p_sum_le
#print axioms Pendulum.Spherical.TangentFrame.mirror_integral
#print axioms Pendulum.Spherical.TangentFrame.weighted_sub_free
#print axioms Pendulum.Spherical.TangentFrame.pairDefect_eq
#print axioms Pendulum.Spherical.TangentFrame.pairDefect_bound

#print axioms Pendulum.Spherical.neighbor_inner
#print axioms Pendulum.Spherical.average_mode
#print axioms Pendulum.Spherical.modes_orthonormal
#print axioms Pendulum.Spherical.modes_total
#print axioms Pendulum.Spherical.fourier_mode
#print axioms Pendulum.Spherical.fourier_transport
#print axioms Pendulum.Spherical.transport_ae_of_rep
#print axioms Pendulum.Spherical.spherical_averaging
#print axioms Pendulum.Spherical.latitude_matrix
#print axioms Pendulum.Spherical.phase_matrix
#print axioms Pendulum.Spherical.spherical_multiplication
#print axioms Pendulum.Spherical.addition

#print axioms Pendulum.Spherical.returnKernel_apply
#print axioms Pendulum.Spherical.returnKernel_nonneg
#print axioms Pendulum.Spherical.returnKernel_integral
#print axioms Pendulum.Spherical.returnKernel_approx
#print axioms Pendulum.Spherical.walkMatrix_apply_ae_of_rep
#print axioms Pendulum.Spherical.walkOperator_ae
#print axioms Pendulum.Spherical.fullStep_hs
#print axioms Pendulum.Spherical.HS.cyclic
#print axioms Pendulum.Spherical.regularized_trace
#print axioms Pendulum.Spherical.closedWalk_trace

#print axioms Pendulum.Spherical.closedWalk_hasSum
#print axioms Pendulum.Spherical.closed_walk_identification
#print axioms Pendulum.Spherical.closedWalk_bound
#print axioms Pendulum.Spherical.closedWalk_slow
#print axioms Pendulum.Spherical.closedWalk_free
#print axioms Pendulum.Spherical.closedWalk_ge_one
#print axioms Pendulum.Spherical.polygon_unit_edge
#print axioms Pendulum.Spherical.midpoint_product
#print axioms Pendulum.Spherical.midpoint_path_trace

#print axioms Pendulum.Spherical.midpointWalk_trace
#print axioms Pendulum.Spherical.midpointWalk_ratio_bound
#print axioms Pendulum.Spherical.geometric_limit
#print axioms Pendulum.Spherical.geometric_uniform

#print axioms Pendulum.Spherical.pathExpectation_act
#print axioms Pendulum.Spherical.midpointExpectation_axis
#print axioms Pendulum.Spherical.axis_path_trace
#print axioms Pendulum.Spherical.midpointExpectation_limit

#print axioms Pendulum.Spherical.neighbor_range
#print axioms Pendulum.Spherical.stepLaw_act
#print axioms Pendulum.Spherical.stepLaw_support
#print axioms Pendulum.Spherical.stepLaw_integral
