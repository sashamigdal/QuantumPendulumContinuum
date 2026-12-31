module

public import Spherical.Identification
public import Spherical.CircleLaw
public import Spherical.Rotor
public import Spherical.Schur

/-!
# Closed spherical walks and the quantum pendulum

In Pendulum.Spherical, spherical_averaging and spherical_multiplication
identify the harmonic matrices on L² of the unit sphere. For bounded
Borel weights, closed_walk_identification gives the trace in any Hilbert
basis. The midpoint version is midpoint_path_trace. The geometric limits
are geometric_limit and geometric_uniform.

The rotor is characterized by rotor_duhamel, rotor_unique, rotor_add
and rotor_generator. The single-arc limit is block_limit.
-/
