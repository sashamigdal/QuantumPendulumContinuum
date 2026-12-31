module

public import Spherical.FieldIntegral

/-!
# Tilting the two fields in a common direction

A common shift z e of the polar fields leaves both endpoint phases
unchanged. The scalar field a labels the unshifted phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

def tiltGenerator (e : Point) (a z : ℝ) : Op := generator a + scale z • coordOp e

def tiltPhase (e : Point) (a z : ℝ) : Op := NormedSpace.exp (tiltGenerator e a z)

def tiltForward (e : Point) (d a z : ℝ) : Op :=
  tiltPhase e a z * step d * tiltPhase e (-a) (-z)

def tiltPair (e : Point) (d a z : ℝ) : Op :=
  tiltForward e d a z * tiltForward e d (-a) (-z)

def tiltJoin (even : Bool) (e : Point) (X : Op) (d a b z : ℝ) : Op :=
  let U := secondFieldMark even X (a-b)
  if even then U else tiltForward e d a z * U * tiltForward e d (-b) (-z)

def tiltTrace (even : Bool) (e : Point) (X Y : Op) (N m : ℕ) (d a b z : ℝ) : ℂ :=
  diagonalTrace (tiltPair e d a z ^ (m/2) * tiltJoin even e X d a b z *
    tiltPair e d b z ^ ((N-m)/2) * (Y * phase (a-b)))

def tiltPotential (e : Point) (a z : ℝ) : Op :=
  (-1/16:ℂ) • (((‖a • north.val + z • e.val‖:ℂ)^2) • (1:Op) -
    (a • latitude + z • coordOp e)^2)

def tiltedRotor (e : Point) (a t z : ℝ) : Op := dysonOp (tiltPotential e a z) t

def tiltHeatTrace (even : Bool) (e : Point) (X Y : Op) (a b t u z : ℝ) : ℂ :=
  diagonalTrace (tiltedRotor e a t z * secondFieldMark even X (a-b) *
    tiltedRotor e b u z * (Y * phase (a-b)))

theorem tiltGenerator_neg (e : Point) (a z : ℝ) :
    tiltGenerator e (-a) (-z) = -tiltGenerator e a z := by
  simp [tiltGenerator,phase_neg,scale,neg_div,add_comm]

end Pendulum.Spherical
