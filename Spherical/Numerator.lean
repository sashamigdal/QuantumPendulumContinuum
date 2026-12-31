module

public import Spherical.Vorticity
public import Spherical.TiltTraceResponse

/-!
# Four contractions in the separated numerator (S36.3)

The outgoing current is written in its gauged commutator form. The
first trace starts at the second edge, with the arcs exchanged. The
change from physical to slow coordinates contributes ε there. For
the two mean responses only the coordinate, not the projection,
changes sign at an odd mark.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

/-- The trace of the outgoing gauged derivative, summed over coordinates.
The factor two changes the normalization [Δ/4,M] to [Δ/2,M]. -/
def currentTrace (even : Bool) (x ξ a b : ℝ) : ℂ :=
  2 * ∑ i : Fin 3, diagonalTrace (phase (a-b) * gaugedRotor (cartesian i) a (ξ^2*x) *
    (phase (secondPhaseArg even (a-b)) * coordOp (cartesian i) * rotor b (ξ^2*(1-x))))

def currentT₁ (even : Bool) (x ξ h : ℝ) : ℂ :=
  separationSign even * currentTrace even (1-x) ξ (-h/(2*(1-x))) (h/(2*x))

def currentT₂ (even : Bool) (x ξ h : ℝ) : ℂ :=
  currentTrace even x ξ (h/(2*x)) (-h/(2*(1-x)))

/-- The common-field response in slow coordinates. The arguments A,F
are the factors at zero and m, respectively. -/
def slowResponse (even : Bool) (x ξ h : ℝ) (j : Fin 3) (A F : C(Point,ℂ)) :=
  let a := h/(2*x)
  let b := -h/(2*(1-x))
  tiltTraceResponse (cartesian j) a b (ξ^2*x) (ξ^2*(1-x))
    (vertexOp F * phase (secondPhaseArg even (a-b))) (vertexOp A * phase (a-b))

def responseU₁ (even : Bool) (x ξ h : ℝ) : ℂ :=
  ∑ i, ∑ j, slowResponse even x ξ h j (component i) (projectionEntry i j)

def responseU₂ (even : Bool) (x ξ h : ℝ) : ℂ :=
  ∑ i, ∑ j, slowResponse even x ξ h j (projectionEntry i j) (component i)

theorem projection_parity (i j : Fin 3) :
    parity * vertexOp (projectionEntry i j) * parity = vertexOp (projectionEntry i j) := by
  have h : (Weight.ofC (projectionEntry i j)).reflect = Weight.ofC (projectionEntry i j) := by
    unfold Weight.reflect Weight.ofC
    congr 1
    funext x
    by_cases h : i = j <;> simp [projectionEntry,h]
  exact (Weight.reflect_matrix _).symm.trans (congrArg Weight.matrix h)

private theorem response_neg (e : Point) (a b t u : ℝ) (X Y : Op) :
    tiltTraceResponse e a b t u (-X) Y = -tiltTraceResponse e a b t u X Y := by
  have h (A : Op) : diagonalTrace (-A) = -diagonalTrace A := by
    simp [diagonalTrace,tsum_neg]
  simp only [tiltTraceResponse,mul_neg,neg_mul,h,neg_add]

private theorem response_terms (even : Bool) {x ξ : ℝ} (hx : 0 < x) (hy : x < 1)
    (hξ : 0 < ξ) (h : ℝ) (i j : Fin 3) :
    meanResponse even x ξ h (cartesian j) (component i) (projectionEntry i j) -
    meanResponse even x ξ h (cartesian j) (projectionEntry i j) (component i) =
      ((1/2:ℝ):ℂ)/Complex.I * (slowResponse even x ξ h j (component i) (projectionEntry i j) -
        separationSign even * slowResponse even x ξ h j (projectionEntry i j) (component i)) := by
  have ht : 0 < ξ^2*x := by positivity
  have hu : 0 < ξ^2*(1-x) := mul_pos (sq_pos_of_pos hξ) (sub_pos.mpr hy)
  have hc : parity * vertexOp (component i) * parity = -vertexOp (component i) := by
    change parity * coordOp (cartesian i) * parity = -coordOp (cartesian i)
    rw [parity_coord,neg_mul,mul_assoc,parity_involution,mul_one]
  unfold meanResponse markedSource
  rw [(tiltHeatTrace_deriv _ _ _ _ _ _ ht hu).deriv,(tiltHeatTrace_deriv _ _ _ _ _ _ ht hu).deriv,← mul_sub]
  cases even <;> simp only [secondFieldMark,slowResponse,separationSign,Bool.false_eq_true,ite_false,
    ite_true,projection_parity,hc,neg_mul,response_neg,one_mul]

theorem radialHeatTrace_response (even : Bool) {x ξ : ℝ} (hx : 0 < x) (hy : x < 1)
    (hξ : 0 < ξ) (h : ℝ) :
    4 * radialHeatTrace even x ξ h = -2 * Complex.I *
      (responseU₁ even x ξ h - separationSign even * responseU₂ even x ξ h) := by
  simp only [radialHeatTrace,response_terms even hx hy hξ h,responseU₁,responseU₂,
    ← Finset.mul_sum,Finset.sum_sub_distrib]
  push_cast
  rw [div_eq_mul_inv,Complex.inv_I]
  ring

theorem incrementHeatTrace_current (even : Bool) (x ξ h : ℝ) :
    4 * incrementHeatTrace even x ξ h = (ξ:ℂ)^2/2 *
      (currentT₁ even x ξ h - separationSign even * currentT₂ even x ξ h) := by
  simp only [incrementHeatTrace,outgoingHeatTrace,currentT₁,currentT₂,currentTrace,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  push_cast
  ring

/-- Equation (S36.3) for the very same numerator as in vorticity_limit. -/
theorem vorticityNumerator_eq (even : Bool) {x ξ : ℝ} (hx : 0 < x) (hy : x < 1)
    (hξ : 0 < ξ) (h : ℝ) :
    vorticityNumerator even x ξ h =
      (ξ:ℂ)^2/2 * (currentT₁ even x ξ h - separationSign even * currentT₂ even x ξ h) -
      2 * Complex.I * (responseU₁ even x ξ h - separationSign even * responseU₂ even x ξ h) := by
  rw [vorticityNumerator,mul_add,incrementHeatTrace_current,radialHeatTrace_response even hx hy hξ]
  ring

end Pendulum.Spherical
