module

public import Spherical.WeakLoss
public import Spherical.LossPhase
public import Spherical.PhaseJump

/-!
# Rotating a path with a field

For the j-th step compare the rotated wave with the original wave
multiplied by the rotation phase accumulated over j steps. Only the
free averages can change the norm of the difference.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open PhaseJump

def shiftedPhase (g : Frame) (θ b : ℝ) := (Weight.ofC (phaseShift g θ b)).matrix

theorem phase_isometric (b : ℝ) (v : Modes) : ‖phase b v‖ = ‖v‖ := by
  refine le_antisymm (contraction (phase_norm b).le v) ?_
  have h := contraction (phase_norm (-b)).le (phase b v)
  rw [← mul_apply_eq_comp,show phase (-b)*phase b = 1 by simpa using phase_cancel (-b)] at h
  exact h

private theorem spin_phase (g : Frame) (θ b : ℝ) (v : Modes) :
    spin (rot g θ) (phase (2*b) v) =
      phase (2*b) (shiftedPhase g θ b (spin (rot g θ) v)) := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    have hm (F f : C(Point,ℂ)) : (Weight.ofC F).matrix (transformC f) = transformC (F*f) :=
      Weight.matrix_ofC _ _
    simp only [← phase_matrix,shiftedPhase,hm,spin_apply]
    congr 1
    ext x
    simp only [pull,mul_apply,ContinuousMap.coe_mk,phaseShift,rot]
    have he : phaseFun (2*b) x * phaseFun (2*(-b)) x = 1 := by
      rw [phaseFun_apply,phaseFun_apply,← Complex.exp_add]
      convert Complex.exp_zero using 2
      unfold scale
      push_cast
      ring
    linear_combination -(phaseFun (2*b) (act (g⁻¹ * turnFrame (Circle.exp θ) * g) x) *
      f (act (g⁻¹ * turnFrame (Circle.exp θ) * g) x)) * he

theorem shifted_mult (g : Frame) (θ b a : ℝ) (v : Modes) :
    shiftedPhase g θ (a+b) (phase (2*b) v) =
      phase (2*b) (shiftedPhase g θ b (shiftedPhase g θ a v)) := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    have hm (F f : C(Point,ℂ)) : (Weight.ofC F).matrix (transformC f) = transformC (F*f) :=
      Weight.matrix_ofC _ _
    simp only [← phase_matrix,shiftedPhase,hm]
    congr 1
    ext x
    simp only [mul_apply,phaseShift_apply]
    rw [add_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring

theorem shifted_zero (g : Frame) (θ : ℝ) (v : Modes) : shiftedPhase g θ 0 v = v := by
  have hz : phaseShift g θ 0 = 1 := by ext; simp [phaseShift_apply]
  rw [shiftedPhase,hz]
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih f => exact (Weight.matrix_ofC _ _).trans (by rw [one_mul]; rfl)

def spinDrift (g : Frame) (θ a : ℝ) (v : Modes) :=
  ‖spin (rot g θ) v - shiftedPhase g θ a v‖^2

theorem spinDrift_zero (g : Frame) (θ : ℝ) (v : Modes) :
    spinDrift g θ 0 v = ‖spin (rot g θ) v - v‖^2 := by rw [spinDrift,shifted_zero]

theorem spinDrift_next (g : Frame) (θ a b : ℝ) (v : Modes) :
    spinDrift g θ (a+b) (phase (2*b) v) = spinDrift g θ a v := by
  unfold spinDrift
  rw [spin_phase,shifted_mult,← map_sub,phase_isometric,← map_sub,shiftedPhase,
    phaseShift_isometry]

theorem spinDrift_comm (g : Frame) (θ b : ℝ) (v : Modes) :
    ‖spin (rot g θ) (phase (2*b) v) - phase (2*b) (spin (rot g θ) v)‖^2 ≤
      2 * spinDrift g θ b v + 2 * spinDrift g θ 0 v := by
  rw [spin_phase,← map_sub,phase_isometric,spinDrift_zero,spinDrift]
  have ha := norm_sub_le_norm_sub_add_norm_sub (shiftedPhase g θ b (spin (rot g θ) v))
    (shiftedPhase g θ b v) (spin (rot g θ) v)
  rw [← map_sub,shiftedPhase,phaseShift_isometry,norm_sub_rev ((Weight.ofC (phaseShift g θ b)).matrix v) (spin (rot g θ) v)] at ha
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
  unfold shiftedPhase
  nlinarith only [sq_nonneg (‖spin (rot g θ) v - v‖ -
    ‖spin (rot g θ) v - (Weight.ofC (phaseShift g θ b)).matrix v‖)]

theorem spinDrift_lower {b : ℝ} (hb : 4 ≤ |b|) (v : Modes) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ |b|⁻¹ ∧ (1/10000:ℝ)*‖v‖^2 ≤
      2 * spinDrift g θ b v + 2 * spinDrift g θ 0 v := by
  obtain ⟨g,θ,hθ,h⟩ := phase_spin_loss hb v
  exact ⟨g,θ,hθ,h.trans (spinDrift_comm g θ b v)⟩

end Pendulum.Spherical
