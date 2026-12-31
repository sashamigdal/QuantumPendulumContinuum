module

public import Spherical.GeoMeasurable

/-!
# Bounded Borel functions on the unit sphere
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

/-- Pointwise representatives allow conditioning at any initial point of the walk. -/
structure Weight where
  val : Point → ℂ
  measurable : Measurable val
  bounded : ∃ M : ℝ, ∀ x, ‖val x‖ ≤ M

instance : CoeFun Weight (fun _ => Point → ℂ) := ⟨Weight.val⟩

def Weight.ofC (f : C(Point,ℂ)) : Weight :=
  ⟨f, f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩

end Pendulum.Spherical
