module

public import Spherical.PathLimit
public import Spherical.CircleLaw
public import Spherical.Rotor
public import Spherical.Schur
public import Spherical.IntegratedWindow
public import Spherical.Numerator
public import Spherical.NoCutoff
public import Spherical.ShortMean
public import Spherical.TiltTraceResponse
public import Spherical.Correlation
public import Spherical.BrownianLoop
public import Spherical.PaperCutoff
public import Spherical.SharpPair

/-!
# Closed spherical walks and the quantum pendulum

In Pendulum.Spherical, spherical_averaging and spherical_multiplication
identify the harmonic matrices on L² of the unit sphere. For bounded
Borel weights, closed_walk_identification gives the trace in any Hilbert
basis. The theorem closed_path_extension constructs the unique measure
for arbitrary continuous observables on all N vertices.

The midpoint limit is geometric_limit. The vertex formula retains phases
at both marks in vertex_integral_limit. The compact-uniform versions
are geometric_uniform and vertex_uniform.

The rotor is characterized by rotor_duhamel, rotor_unique, rotor_add
and rotor_generator. The single-arc limit is block_limit.
The comparison with the free pair in S38.22 is pair_domination and
pair_norm_sharp. The trace bounds are feynman_kac and ratio_envelope.
Theorem brownian_loop_formula_axis gives the two occupation integrals
of Theorem 6.7(b) on a continuous spherical loop. The corresponding
finite walk convergence is midpoint_brownian_limit. For Theorem 6.7(c),
midpoint_angle_average_paper proves the normalized limit on (0, Nπ²/36].
The integrated bulk denominator is treated in physical_bulk_limit and
physical_bulk_power_no_cutoff.

For the two vorticities, vorticity_limit and vorticity_uniform treat
separated marks. Theorem integrated_even_walk includes every distinct
mark, the coincident subtraction and the full angular integrals.
For the original unordered sums, conditional_correlation_limit gives
N C_N(h) → C(h), including the case of zero lower angular cutoff.
-/
