module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A summable bound with the spherical multiplicities

The two ranges of the Legendre estimates will give a bound on the fourth
power of each multiplier. Taking powers and telescoping a rational function
avoids the integral comparison in Supplement §S38.6.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

/-- Majorant for a whole degree, including all its magnetic indices. -/
def majorant (a : ℝ) (l : ℕ) : ℝ :=
  (2 * (l : ℝ) + 1) / (1 + a * l^2)^2

theorem majorant_nonneg {a : ℝ} (ha : 0 < a) (l : ℕ) : 0 ≤ majorant a l := by
  unfold majorant
  positivity

private theorem compare_step {a : ℝ} (ha : 0 < a) (l : ℕ) :
    majorant a (l+1) ≤ 3 / a / (1 + a * l^2) - 3 / a / (1 + a * ((l+1:ℕ):ℝ)^2) := by
  unfold majorant
  push_cast
  have h : 1 + a * (l:ℝ)^2 ≤ 1 + a * (l+1:ℝ)^2 := by gcongr; linarith
  calc
    _ ≤ (3 * (2*(l:ℝ)+1)) / ((1 + a * l^2) * (1 + a * (l+1:ℝ)^2)) := by
      rw [sq (1 + _)]
      gcongr
      linarith [(Nat.cast_nonneg (α := ℝ) l)]
    _ = _ := by field_simp; ring

theorem majorant_partial {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ l ∈ range N, majorant a l ≤ 1 + 3 / a := by
  cases N with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    rw [sum_range_succ']
    have h := sum_le_sum (s := range n) (fun i _ => compare_step ha i)
    rw [sum_range_sub' (fun i : ℕ => 3 / a / (1 + a * (i:ℝ)^2))] at h
    have h0 : majorant a 0 = 1 := by simp [majorant]
    rw [h0]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, div_one] at h
    linarith [show 0 ≤ 3 / a / (1 + a * (n:ℝ)^2) by positivity]

theorem majorant_summable {a : ℝ} (ha : 0 < a) : Summable (majorant a) :=
  summable_of_sum_range_le (majorant_nonneg ha) (majorant_partial ha)

theorem majorant_sum {a : ℝ} (ha : 0 < a) : ∑' l, majorant a l ≤ 1 + 3 / a :=
  Real.tsum_le_of_sum_range_le (majorant_nonneg ha) (majorant_partial ha)

/-- An eighth power already has a summable tail in dimension two. -/
theorem weighted_power_bound {z a : ℝ} (l k : ℕ) (hk : 4 ≤ k)
    (ha : 0 ≤ a) (hz : |z| ≤ 1) (h : z^4 * (1 + a * l^2) ≤ 1) :
    (2 * (l:ℝ) + 1) * (z ^ k)^2 ≤ majorant (k * a / 7) l := by
  let m := k / 4
  have hkm : (k:ℝ) ≤ 7 * (m:ℝ) := by
    exact_mod_cast (show k ≤ 7 * m by unfold m; omega)
  have hb : 1 + (k:ℝ) * a / 7 * l^2 ≤ (1 + a * (l:ℝ)^2)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 ≤ a * (l:ℝ)^2 by positivity] : -2 ≤ a * (l:ℝ)^2) m)
    nlinarith [mul_le_mul_of_nonneg_right hkm (show 0 ≤ a * (l:ℝ)^2 by positivity)]
  have hsq : (z ^ k)^2 ≤ ((z^4)^m)^2 := by
    rw [← pow_mul z 4 m, ← sq_abs (z ^ k), ← sq_abs (z ^ (4 * m)), abs_pow, abs_pow]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (abs_nonneg z) hz (show 4*m ≤ k by unfold m; omega)) 2
  unfold majorant
  rw [le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  calc
    _ ≤ ((z^4)^m)^2 * ((1 + a * (l:ℝ)^2)^m)^2 := by
      gcongr
    _ = ((z^4 * (1 + a * (l:ℝ)^2))^m)^2 := by rw [mul_pow, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) h)

end Pendulum.Spherical
