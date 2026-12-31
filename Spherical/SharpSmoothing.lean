module

public import Spherical.Block

/-!
# Smoothing at the scale of the square root of the number of steps

The layer estimate involves one term per degree. For k ≥ 4 the envelope
to the k-th power is bounded by a reciprocal quadratic with scale k δ².
Telescoping a reciprocal linear function controls its sum by a constant
times 1 + 1/(√k δ). This preserves the spherical return-mass scale when
two Hilbert–Schmidt estimates are multiplied.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

private theorem reciprocal_diff {u : ℝ} (hu : 0 < u) (l : ℕ) :
    1 / (1 + u^2 * ((l+1:ℕ):ℝ)^2) ≤
      2 / u / (1 + u * l) - 2 / u / (1 + u * ((l+1:ℕ):ℝ)) := by
  push_cast
  calc
    _ ≤ 2 / ((1 + u * l) * (1 + u * ((l:ℝ)+1))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : 1 + u*l ≤ 1 + u*((l:ℝ)+1) := by linarith
      nlinarith [sq_nonneg (1 - u * ((l:ℝ)+1)),
        mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1 + u * ((l:ℝ)+1))]
    _ = _ := by field_simp; ring

private theorem reciprocal_partial {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ∑ l ∈ range N, 1 / (1 + u^2 * (l:ℝ)^2) ≤ 1 + 2 / u := by
  cases N with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ n =>
    rw [sum_range_succ']
    have h := sum_le_sum (s := range n) (fun i _ => reciprocal_diff hu i)
    rw [sum_range_sub' (fun i : ℕ => 2 / u / (1 + u * (i:ℝ)))] at h
    simp only [Nat.cast_zero, mul_zero, add_zero, div_one] at h
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, div_one]
    linarith [show 0 ≤ 2 / u / (1 + u * (n:ℝ)) by positivity]

private theorem profile_quadratic {δ : ℝ} {k : ℕ} (hk : 4 ≤ k) (l : ℕ) :
    (profile δ).d l ^ k ≤ 1 / (1 + (k * (gap * δ^2) / 7) * (l:ℝ)^2) := by
  have hg := gap_pos
  have hz := (profile δ).pos l
  have h := weighted_power_bound l k hk (by positivity)
    ((abs_of_pos hz).le.trans ((profile δ).unit l)) (profile_eq δ l).le
  unfold majorant at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (l:ℝ) + 1)
  rwa [← mul_div_assoc, mul_one]

theorem profile_partial_sharp (δ : ℝ) (hδ : 0 < δ) {k : ℕ} (hk : 4 ≤ k) (N : ℕ) :
    ∑ l ∈ range N, (profile δ).d l ^ k ≤
      1 + 2 / Real.sqrt (k * (gap * δ^2) / 7) := by
  have hg := gap_pos
  have hk' : 0 < k := by omega
  refine (sum_le_sum ?_).trans (reciprocal_partial (by positivity) N)
  intro i _
  rw [Real.sq_sqrt (by positivity)]
  exact profile_quadratic hk i

theorem simplify_sqrt_bound {a : ℝ} (ha : 0 < a) :
    1 + 2 / Real.sqrt (a/7) ≤ Real.sqrt (2 + 56 / a) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h : (2 / Real.sqrt (a/7))^2 = 28 / a := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  calc
    _ ≤ 2 + 2 * (2 / Real.sqrt (a/7))^2 := by nlinarith [sq_nonneg (1 - 2 / Real.sqrt (a/7))]
    _ = _ := by rw [h]; ring

/-- Two complete pairs suffice. The bound is uniform in the field. -/
theorem pair_smoothing_sharp (δ b : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    {j : ℕ} (hj : 2 ≤ j) :
    HS (pair δ b ^ j) ∧
      hsNorm (pair δ b ^ j) ≤ Real.sqrt (2 + 56 / (2 * (j:ℝ) * (gap * δ^2))) := by
  have hg := gap_pos
  have hj' : 0 < j := by omega
  apply (profile δ).tests_hs
    (pair_tests (profile_factor _ δ hδ hd (step_apply δ hδ hd))
      (phase_norm b).le (phase_norm (-b)).le j)
  intro N
  have h := profile_partial_sharp δ hδ (show 4 ≤ 2*j by omega) N
  push_cast at h
  exact h.trans (simplify_sqrt_bound (by positivity))

end Pendulum.Spherical
