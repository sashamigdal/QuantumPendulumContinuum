module

public import Spherical.DifferenceArc
public import Spherical.Cyclic

/-!
# Phase factors and differences on separate arcs

The last step of a biased pair is preceded by contractions in the
operator product. Thus the quadratic comparison bounds the change
in the energy under a phase multiplier. This supplies the required
energy control without a differentiability hypothesis on the input.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open scoped InnerProductSpace

private theorem pair_value_bound (δ b : ℝ) (v : Modes) :
    ‖pair δ b v‖ ≤ ‖step δ (phase b v)‖ := by
  have h := (phase_norm b).le
  have h' := (phase_norm (-b)).le
  simp only [pair,mul_apply_eq_comp]
  exact (contraction h _).trans ((contraction (step_norm _) _).trans
    ((contraction h' _).trans (contraction h' _)))

theorem phase_energy_sq {δ b C : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (hc : ‖pair δ b - step δ ^ 2‖ ≤ C * δ^2) (v : Modes) :
    stepLoss δ (phase b v)^2 ≤ 2 * stepLoss δ v ^ 2 + 2*C * (δ*‖v‖)^2 := by
  have h₁ : ‖step δ v‖^2 ≤ ‖v‖ * ‖(step δ ^ 2) v‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) v ((step δ ^ 2) v)
    rw [sq (step δ), mul_apply_eq_comp, ← adjoint_inner_left, step_adjoint δ hd hu,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h
    exact h
  have h₂ : ‖(step δ ^ 2) v‖ ≤ ‖step δ (phase b v)‖ + C * δ^2 * ‖v‖ := by
    have h := (pair δ b - step δ ^ 2).le_of_opNorm_le hc v
    rw [sub_apply, norm_sub_rev] at h
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h (pair_value_bound δ b v)).trans_eq
      (add_comm _ _))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  rw [stepLoss_sq,stepLoss_sq]
  linarith only [h₃, pow_le_pow_left₀ (norm_nonneg _) (contraction (phase_norm b).le v) 2,
    sq_nonneg (‖v‖-‖step δ (phase b v)‖)]

/-- The energy constant is common to every phase in a bounded interval. -/
theorem energy_phase (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {δ b : ℝ}, 0 < δ → δ ≤ Real.pi/4 → |b| ≤ B →
      EnergyBound δ D (phase b) := by
  obtain ⟨C,hC,hc⟩ := pair_comparison_uniform B
  refine ⟨Real.sqrt (2+2*C),by positivity,?_⟩
  intro δ b hd hu hb
  refine ⟨by positivity,(phase_norm _).le,fun v => ?_⟩
  have h : 0 ≤ stepLoss δ v := Real.sqrt_nonneg _
  have hδ : 0 ≤ δ*‖v‖ := by positivity
  have h₁ := pow_le_pow_left₀ h (le_add_of_nonneg_right hδ) 2
  have h₂ := pow_le_pow_left₀ hδ (le_add_of_nonneg_left h) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [phase_energy_sq hd hu (hc _ _ hd hu hb) v,
    h₁, mul_le_mul_of_nonneg_left h₂ hC]

/-- One difference on each of two positive-time arcs costs δ⁴ in the
trace. The directions of the increments need not coincide. -/
theorem difference_two_arcs {a : ℝ} (ha : 0 < a) (t B D : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ b c : ℝ} {j k : ℕ} {A F : Op}, 0 < δ → δ ≤ Real.pi/4 →
      |b| ≤ B → |c| ≤ B → 4 ≤ j → 4 ≤ k → a ≤ j * δ^2 → j * δ^2 ≤ t →
      a ≤ k * δ^2 → k * δ^2 ≤ t → EnergyBound δ D A → EnergyBound δ D F →
      ∀ e f : Point, ‖diagonalTrace (difference δ e * (A * pair δ b ^ j) *
        (difference δ f * (F * pair δ c ^ k)))‖ ≤ M * δ^4 := by
  obtain ⟨M,hM,h⟩ := scaledDifference_insert_hs ha t B D
  refine ⟨M*M,by positivity,?_⟩
  intro δ b c j k A F hd hu hb hc hj hk hj₁ hj₂ hk₁ hk₂ hA hF e f
  obtain ⟨hp,hp'⟩ := h hd hu hb hj hj₁ hj₂ hA e
  obtain ⟨hq,hq'⟩ := h hd hu hc hk hk₁ hk₂ hF f
  let P := difference δ e * (A * pair δ b ^ j)
  let Q := difference δ f * (F * pair δ c ^ k)
  have hs : ‖diagonalTrace ((δ^2)⁻¹ • P * ((δ^2)⁻¹ • Q))‖ ≤ M*M := by
    rw [← smul_mul_assoc, ← smul_mul_assoc]
    exact (hp.schwarz hq).trans (mul_le_mul hp' hq' (Real.sqrt_nonneg _) hM)
  have he : (δ^2)⁻¹ • P * ((δ^2)⁻¹ • Q) = (δ^4)⁻¹ • (P * Q) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, ← pow_add]
  rw [he, diagonalTrace] at hs
  simp only [smul_apply, ← Complex.coe_smul, inner_smul_right, tsum_mul_left] at hs
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
    mul_comm (δ^4)] at hs
  exact hs

end Pendulum.Spherical
