module

public import Spherical.Ideal
public import Spherical.Sections
public import Spherical.Pair

/-!
# The trace calculus on the complex Hilbert space of all spherical modes

This instance discharges the ideal, trace and projection laws used by
the continuum theorem. The trace is the sum of diagonal matrix elements.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

def calculus : Calculus Modes where
  S := HS
  size := hsNorm
  e := basis
  Q := highModes
  count L := L*L
  form := form
  pos _ := Real.sqrt_nonneg _
  cut := highModes_norm
  closedSub := HS.closedSub
  left := HS.left
  right := HS.right
  leftBound := HS.leftBound
  rightBound := HS.rightBound
  split := HS.split
  vanish := HS.vanish
  subL := HS.subL
  subR := HS.subR
  schwarz := HS.schwarz

end Pendulum.Spherical
