module

public import Spherical.RotationLoss

/-!
# Weak error of one spherical average

The Legendre multipliers stay uniformly above −1. Factor 1 − T
through the two square roots of 1 − T², one on each test vector.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped InnerProductSpace ComplexConjugate

private theorem one_add_legendre {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4) (l : ℕ) :
    1 ≤ 512 * (1+p l β) := by
  rcases le_or_gt ((l:ℝ)*(l+1)*Real.sin (β/2)^2) 1 with hl | hl
  · linarith [(p_low _ _ hl).1]
  · nlinarith [p_high_gap _ β hd hu hl,sq_nonneg (1+p l β)]

private theorem loss_inner (β : ℝ) (v w : Modes) :
    ⟪lossOp β v,w⟫_ℂ = ⟪v,lossOp β w⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [lossOp,diag_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem free_weak_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4) (u v : Modes) :
    ‖⟪u - step β u, v⟫_ℂ‖ ≤ 512 * stepLoss β u * stepLoss β v := by
  let f := fun l => (512 * (1+p l β))⁻¹
  have hf (l : ℕ) : |f l| ≤ 1 := by
    have hp := one_add_legendre hd hu l
    unfold f
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
    exact inv_le_one_of_one_le₀ hp
  have he : u - step β u = (512:ℂ) • lossOp β (diag f hf (lossOp β u)) := by
    apply lp.ext
    funext i
    have h : p i.sqrt β ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one _ _ hd hu)
    have hp : 0 < 1+p i.sqrt β := by linarith [one_add_legendre hd hu i.sqrt]
    have he' : 1-p i.sqrt β =
        512 * (Real.sqrt (1-p i.sqrt β^2))^2 * f i.sqrt := by
      rw [Real.sq_sqrt (sub_nonneg.mpr h)]
      unfold f
      field_simp
      ring
    change u i - step β u i = 512 * (lossOp β (diag f hf (lossOp β u))) i
    rw [step_apply _ hd hu,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,he']
    simp only [lossOp,diag_apply]
    push_cast
    ring
  rw [he,inner_smul_left,loss_inner,norm_mul,RCLike.norm_conj,Complex.norm_ofNat,
    ← lossOp_norm_apply hd hu,← lossOp_norm_apply hd hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (contraction (diag_norm _ _) _) (norm_nonneg _))) (by norm_num)

end Pendulum.Spherical
