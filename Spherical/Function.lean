module

public import Spherical.Geo
public import Spherical.HarmonicPolyMatrix
public import Spherical.Separation
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Continuous spherical modes

The polar coordinate is the first Cartesian coordinate. The remaining two
coordinates form a complex number, so no choice of longitude is needed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped ComplexConjugate

def Zfun : C(Point,ℂ) := ⟨fun x => height x, height_continuous.ofReal⟩
def Wfun : C(Point,ℂ) := ⟨horizontal, horizontal_continuous⟩

def mode (i : ℕ) : C(Point,ℂ) :=
  ⟨fun x => harmonic i (height x) (horizontal x),
    by have c := (harmonic_continuous i).comp (height_continuous.ofReal.prodMk horizontal_continuous)
       exact c⟩

theorem mode_apply (i : ℕ) (x : Point) :
    mode i x = harmonic i (height x) (horizontal x) := rfl

theorem mode_index (l j : ℕ) (hj : j ≤ l+l) (x : Point) :
    mode (l*l+j) x = raw l j (height x) (horizontal x) / (rawNorm l j : ℂ) := by
  rw [mode_apply, harmonic, Nat.sqrt_add_eq l hj, Nat.add_sub_cancel_left]

theorem mode_height_up (i : ℕ) :
    Zfun * mode (up i) = (coeff (up i) : ℂ) • mode (up (up i)) + (coeff i : ℂ) • mode i := by
  ext x : 1
  exact harmonic_height_up i _ _ (point_eq x)

theorem mode_height_edge (i : ℕ) (h : ¬ ∃ k, up k = i) :
    Zfun * mode i = (coeff i : ℂ) • mode (up i) := by
  ext x : 1
  exact harmonic_height_edge i h _ _ (point_eq x)

end Pendulum.Spherical
