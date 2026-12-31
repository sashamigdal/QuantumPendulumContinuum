module

public import Spherical.VariationLimit

/-!
# Strong limit and boundedness of the difference quotient

For a step A and a skew-adjoint generator Y, only the normalized single,
double and mixed commutators enter. We use the integral Taylor formula
before passing to the limit so that the field need not be small.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

variable {Y A : ℕ → Op} {Z W : Op} {δ : ℕ → ℝ}

theorem curvature_uniform (hy : ∀ n, Y n ∈ skewAdjoint Op) (ha : ∀ n, ‖A n‖ ≤ 1)
    (hf : Strong (fun n => (δ n)⁻¹ • bracket (Y n) (A n)) 0)
    (hd : Strong (fun n => ((δ n)^2)⁻¹ • bracket (Y n) (bracket (Y n) (A n))) W) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, ‖((δ n)^2)⁻¹ • curvature (Y n) (A n) s‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨B,hB⟩ := hd.bound
  refine ⟨2*(B+C^2), ?_⟩
  filter_upwards [hC,hB] with n hc hb
  intro s
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [norm_smul, mul_pow, ← norm_pow, inv_pow] at hsq
  rw [norm_smul] at hb ⊢
  exact (mul_le_mul_of_nonneg_left (curvature_bound (hy n) (ha n) s)
    (norm_nonneg _)).trans (by linarith only [hb, hsq])

/-- The factor 2 in the clock is the duration of a pair. -/
theorem defect_strong (hy : Tendsto Y atTop (𝓝 Z)) (hs : ∀ n, Y n ∈ skewAdjoint Op)
    (ha : Strong A 1) (hu : ∀ n, ‖A n‖ ≤ 1)
    (hf : Strong (fun n => (δ n)⁻¹ • bracket (Y n) (A n)) 0)
    (hd : Strong (fun n => ((δ n)^2)⁻¹ • bracket (Y n) (bracket (Y n) (A n))) W)
    (hm : Strong (fun n => ((δ n)^2)⁻¹ • bracket (bracket (Y n) (A n)) (A n)) 0)
    (hw : Commute Z W) :
    Strong (fun n => (2 * (δ n)^2)⁻¹ • (path (Y n) (A n) 1 - (A n)^2))
      ((1/2:ℝ) • W) := by
  have h := weighted_integral (fun n s => ((δ n)^2)⁻¹ • curvature (Y n) (A n) s)
    (W+W) (fun n => (continuous_const (y := ((δ n)^2)⁻¹)).smul (curvature_cont (Y n) (A n)))
    (curvature_uniform hs hu hf hd) (curvature_strong hy ha hf hd hw)
  have h₁ := hm.add h
  have he (n : ℕ) :
      (2 * (δ n)^2)⁻¹ • (path (Y n) (A n) 1 - (A n)^2) =
      (1/2 : ℝ) • (((δ n)^2)⁻¹ • bracket (bracket (Y n) (A n)) (A n) +
        ∫ s : ℝ in 0..1, (1-s) • (((δ n)^2)⁻¹ • curvature (Y n) (A n) s)) := by
    rw [path_taylor, mul_inv, ← one_div (2:ℝ), mul_smul, smul_add,
      ← intervalIntegral.integral_smul]
    congr 2
    exact intervalIntegral.integral_congr fun s _ => smul_comm _ _ _
  have h₂ : (0 : Op) + (1/2:ℝ) • (W+W) = W := by
    rw [zero_add, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
  rw [h₂] at h₁
  simp_rw [he]
  obtain ⟨C,hC⟩ := h₁.bound
  refine ⟨⟨‖(1/2 : ℝ)‖*C, ?_⟩, fun x => (h₁.point x).const_smul (1/2:ℝ)⟩
  filter_upwards [hC] with n hn
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

end Pendulum.Spherical
