module

public import Spherical.PathLimit
public import Spherical.CircleLaw
public import Spherical.Rotor
public import Spherical.Schur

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
-/
