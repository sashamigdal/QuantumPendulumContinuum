module

public import Spherical.LossPhase
public import Spherical.WeakLoss

/-!
# A free step in the presence of a rotated phase

Compare the squared distance between the rotated and rephased vectors
before and after one spherical average. In the difference of the two
mixed inner products the step error is tested against vectors whose
energy is controlled by the Lipschitz estimate for the shifted phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped InnerProductSpace ComplexConjugate

theorem phaseShift_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (g : Frame) (θ b : ℝ) (v : Modes) :
    stepLoss β ((Weight.ofC (phaseShift g θ b)).matrix v) ≤
      2 * (stepLoss β v + β * (|b| * |θ|) * ‖v‖) := by
  have h : 0 ≤ stepLoss β v := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  refine (stepLoss_lipschitz hd hu (by positivity) _ (phaseShift_unit g θ b)
    (spin_phase_lipschitz g θ b) v).trans ?_
  nlinarith only [sq_nonneg (stepLoss β v),
    sq_nonneg (β * (|b| * |θ|) * ‖v‖),
    show 0 ≤ stepLoss β v * (β * (|b| * |θ|) * ‖v‖) by positivity]

theorem shifted_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (g : Frame) (θ b : ℝ) (v : Modes) :
    let R := spin (g⁻¹ * turnFrame (Circle.exp θ) * g)
    let D := (Weight.ofC (phaseShift g θ b)).matrix
    ‖R (step β v) - D (step β v)‖^2 ≤ ‖R v - D v‖^2 +
      10000 * (stepLoss β v^2 + (β * (|b| * |θ|) * ‖v‖) * stepLoss β v) := by
  intro R D
  let r := g⁻¹ * turnFrame (Circle.exp θ) * g
  let U := 2 * (stepLoss β v + β * (|b| * |θ|) * ‖v‖)
  have h₀ : 0 ≤ stepLoss β v := Real.sqrt_nonneg _
  have h₁ : ‖⟪R v,D v⟫_ℂ - ⟪R (step β v),D v⟫_ℂ‖ ≤ 512 * stepLoss β v * U := by
    have h := free_weak_loss hd hu (spin r v) (D v)
    rw [Intertwines.free r ⟨hd,hu⟩,spin_stepLoss hd hu,inner_sub_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (phaseShift_loss hd hu g θ b v) (by positivity))
  have h₂ : ‖⟪R (step β v),D v⟫_ℂ - ⟪R (step β v),D (step β v)⟫_ℂ‖ ≤
      512 * stepLoss β v * U := by
    let W := (Weight.ofC (phaseShift g θ (-b))).matrix
    have hW : stepLoss β (W (R (step β v))) ≤ U := by
      have h := phaseShift_loss hd hu g θ (-b) (spin r (step β v))
      rw [spin_stepLoss hd hu,abs_neg,LinearIsometry.norm_map] at h
      refine h.trans ?_
      unfold U
      gcongr
      · exact stepLoss_step hd hu v
      · exact contraction (step_norm _) _
    rw [← inner_sub_right,← map_sub,← inner_conj_symm,RCLike.norm_conj]
    unfold D
    rw [phaseShift_adjoint]
    exact (free_weak_loss hd hu v _).trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have h₃ := (Complex.re_le_norm (⟪R v,D v⟫_ℂ - ⟪R (step β v),D (step β v)⟫_ℂ)).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ ⟪R (step β v),D v⟫_ℂ _).trans (add_le_add h₁ h₂))
  rw [Complex.sub_re] at h₃
  have hD (u : Modes) : ‖D u‖ = ‖u‖ := phaseShift_isometry _ _ _ _
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),LinearIsometry.norm_map,LinearIsometry.norm_map,
    hD,hD]
  change ‖step β v‖^2 - 2 * (⟪R (step β v),D (step β v)⟫_ℂ).re + ‖step β v‖^2 ≤
    ‖v‖^2 - 2 * (⟪R v,D v⟫_ℂ).re + ‖v‖^2 + _
  unfold U at h₃
  linarith only [h₃,sq_nonneg (stepLoss β v),stepLoss_sq β v,
    show 0 ≤ β * (|b| * |θ|) * ‖v‖ * stepLoss β v by positivity]

end Pendulum.Spherical
