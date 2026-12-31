module

public import Spherical.Bound
public import Spherical.Layers

/-!
# Smoothing for the Legendre walk with intervening contractions

The envelope d(l) = (1 + g δ² l²)^(-1/4) dominates |Pₗ(cos δ)|.
The proof keeps the full space of modes throughout. In particular a
phase need not commute with a spectral projection.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

def profile (δ : ℝ) : Envelope where
  d l := (Real.sqrt (Real.sqrt (1 + gap * δ^2 * (l:ℝ)^2)))⁻¹
  pos l := by have := gap_pos; positivity
  unit l := by
    have := gap_pos
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt, Real.one_le_sqrt]
    exact le_add_of_nonneg_right (by positivity)
  decr := by
    intro l j h
    have := gap_pos
    dsimp
    gcongr

theorem profile_eq (δ : ℝ) (l : ℕ) :
    (profile δ).d l ^ 4 * (1 + gap * δ^2 * (l:ℝ)^2) = 1 := by
  have := gap_pos
  change ((Real.sqrt (Real.sqrt _))⁻¹)^4 * _ = _
  rw [inv_pow, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

theorem p_le_profile (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) :
    |p l δ| ≤ (profile δ).d l := by
  have := gap_pos
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ((profile δ).pos l).le
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]
  exact le_of_mul_le_mul_right ((p_envelope l δ hδ hd).trans (profile_eq δ l).symm.le)
    (by positivity)

theorem profile_partial (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (hj : 4 ≤ j) (N : ℕ) :
    ∑ l ∈ range N, (profile δ).d l ^ (2*j) ≤ 1 + 3 / (j * (gap * δ^2) / 7) := by
  have := gap_pos
  have hj' : 0 < j := by omega
  refine (sum_le_sum ?_).trans (majorant_partial (by positivity) N)
  intro l _
  have hp := (profile δ).pos l
  rw [mul_comm 2 j, pow_mul]
  apply le_trans _ (weighted_power_bound l j hj (by positivity)
    ((abs_of_pos hp).le.trans ((profile δ).unit l)) (profile_eq δ l).le)
  exact le_mul_of_one_le_left (sq_nonneg _) (by simp)

theorem profile_factor (T : Op) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (he : ∀ v : Modes, ∀ i : ℕ, T v i = (p i.sqrt δ : ℂ) * v i) :
    ∃ V : Op, ‖V‖ ≤ 1 ∧ T = (profile δ).clip 0 * V := by
  have hr (l : ℕ) : |p l δ / (profile δ).d l| ≤ 1 := by
    have h := (profile δ).pos l
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact p_le_profile l δ hδ hd
  refine ⟨diag _ hr, diag_norm _ _, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change T v i = (profile δ).clip 0 (diag _ hr v) i
  simp only [he, Envelope.clip, diag_apply, zero_max, Complex.ofReal_div]
  rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast ((profile δ).pos i.sqrt).ne' :
    ((profile δ).d i.sqrt : ℂ) ≠ 0)]

/-- Test any number of complete pairs. Only the two phase norms enter. -/
theorem pair_tests {T U V : Op} {D : Envelope}
    (hf : ∃ W : Op, ‖W‖ ≤ 1 ∧ T = D.clip 0 * W)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (j : ℕ) :
    D.Tests (2*j) (((U*T*V)*(V*T*U)) ^ j) := by
  obtain ⟨W,hw,rfl⟩ := hf
  induction j with
  | zero =>
    rw [pow_zero, mul_zero]
    exact D.tests_zero (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
                           intro v; rw [one_mul]; exact le_rfl)
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    simp only [← mul_assoc]
    have h₁ := D.tests_right (D.tests_right (D.tests_clip (D.tests_right ih hu)) hw) hv
    exact D.tests_right (D.tests_right (D.tests_clip (D.tests_right h₁ hv)) hw) hu

end Pendulum.Spherical
