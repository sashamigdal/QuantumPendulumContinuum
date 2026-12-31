module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Legendre eigenvalues of the free step

The variable in mathlib's shifted Legendre polynomial is s = (1 − cos δ)/2.
The coefficient identities below derive the three-term recurrence directly
from the binomial coefficients, including the ends of the finite sums.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Polynomial

/-- Legendre polynomial of degree l evaluated at 1 − 2s. -/
def leg (l : ℕ) (s : ℝ) : ℝ := aeval s (shiftedLegendre l)

/-- The free-step multiplier Pₗ(cos δ) of §S38.6. -/
def p (l : ℕ) (δ : ℝ) : ℝ := leg l (Real.sin (δ / 2) ^ 2)

theorem cos_half_eq (δ : ℝ) : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (δ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  linear_combination h + Real.sin_sq_add_cos_sq (δ / 2)

@[simp] theorem p_zero (δ : ℝ) : p 0 δ = 1 := by
  simp [p, leg, shiftedLegendre]

@[simp] theorem p_one (δ : ℝ) : p 1 δ = Real.cos δ := by
  rw [cos_half_eq]
  norm_num [p, leg, shiftedLegendre, Finset.sum_range_succ]
  rw [map_ofNat]
  ring

private theorem choose_row (l k : ℕ) :
    ((l.choose k : ℤ)) * (l + 1 : ℤ) =
      (((l+1).choose k : ℤ)) * (l + 1 - k : ℤ) := by
  by_cases h : k ≤ l + 1
  · simpa only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] using
      congrArg Nat.cast (Nat.choose_mul_succ_eq l k) (α := ℕ) (β := ℤ)
  · simp [Nat.choose_eq_zero_of_lt (by omega : l < k),
      Nat.choose_eq_zero_of_lt (by omega : l + 1 < k)]

private theorem choose_col (l k : ℕ) :
    (l.choose (k+1) : ℤ) * (k + 1 : ℤ) = (l.choose k : ℤ) * (l - k : ℤ) := by
  by_cases h : k ≤ l
  · simpa only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq l k)
  · simp [Nat.choose_eq_zero_of_lt (by omega : l < k),
      Nat.choose_eq_zero_of_lt (by omega : l < k + 1)]

private theorem choose_diag (l k : ℕ) :
    ((l+1).choose (k+1) : ℤ) * (k + 1 : ℤ) = (l + 1 : ℤ) * (l.choose k : ℤ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq l k).symm

private theorem coeff_leg (l k : ℕ) : (shiftedLegendre l).coeff k =
    (-1 : ℤ) ^ k * l.choose k * (l + k).choose k := by
  rw [coeff_shiftedLegendre, Nat.choose_symm_add (a := l)]

/-- Consecutive coefficients in a row, without a division by a coefficient
that can vanish beyond the degree of the polynomial. -/
theorem leg_coeff_succ (l k : ℕ) :
    (k + 1 : ℤ)^2 * (shiftedLegendre l).coeff (k+1) =
      -((l : ℤ) - k) * (l + k + 1 : ℤ) * (shiftedLegendre l).coeff k := by
  rw [coeff_leg, coeff_leg, pow_succ, ← Nat.add_assoc]
  have h := choose_diag (l + k) k
  push_cast at h
  linear_combination
    -(-1 : ℤ)^k * (((l + k + 1).choose (k+1) : ℤ)) * (k+1 : ℤ) * choose_col l k
    - (-1 : ℤ)^k * (l.choose k : ℤ) * (l - k : ℤ) * h

private theorem coeff_above (l k : ℕ) :
    (k + 1 : ℤ)^2 * (shiftedLegendre (l+2)).coeff (k+1) =
      -((l : ℤ) + k + 3) * (l + k + 2 : ℤ) * (shiftedLegendre (l+1)).coeff k := by
  rw [coeff_leg, coeff_leg, pow_succ, show l+2+(k+1) = l+k+2+1 by omega,
    show l+1+k = l+k+1 by omega]
  have h₁ := choose_diag (l+1) k
  have h₂ := choose_diag (l+k+2) k
  have h₃ := choose_row (l+k+1) k
  push_cast at h₁ h₂ h₃
  linear_combination
    -(-1 : ℤ)^k * ((l+k+2+1).choose (k+1) : ℤ) * (k+1 : ℤ) * h₁
    - (-1 : ℤ)^k * ((l+1).choose k : ℤ) * (l+2 : ℤ) * h₂
    + (-1 : ℤ)^k * ((l+1).choose k : ℤ) * (l+k+3 : ℤ) * h₃

private theorem coeff_below (l k : ℕ) :
    (k + 1 : ℤ)^2 * (shiftedLegendre l).coeff (k+1) =
      -((l : ℤ) - k) * (l + 1 - k : ℤ) * (shiftedLegendre (l+1)).coeff k := by
  rw [coeff_leg, coeff_leg, pow_succ, ← Nat.add_assoc, show l+1+k = l+k+1 by omega]
  have h₁ := choose_col l k
  have h₂ := choose_diag (l+k) k
  have h₃ := choose_row (l+k) k
  have h₄ := choose_row l k
  push_cast at h₂ h₃
  linear_combination
    -(-1 : ℤ)^k * ((l+k+1).choose (k+1) : ℤ) * (k+1 : ℤ) * h₁
    - (-1 : ℤ)^k * (l.choose k : ℤ) * (l-k : ℤ) * h₂
    - (-1 : ℤ)^k * (l.choose k : ℤ) * (l-k : ℤ) * h₃
    - (-1 : ℤ)^k * ((l+k+1).choose k : ℤ) * (l-k : ℤ) * h₄

/-- Three-term recurrence before evaluation. -/
theorem shifted_recur (l : ℕ) :
    C (l + 2 : ℤ) * shiftedLegendre (l+2) =
      C (2 * l + 3 : ℤ) * (shiftedLegendre (l+1) - C 2 * (X * shiftedLegendre (l+1))) -
        C (l + 1 : ℤ) * shiftedLegendre l := by
  ext k
  simp only [coeff_sub, coeff_C_mul]
  cases k with
  | zero =>
    simp [coeff_leg]
    ring
  | succ k =>
    rw [coeff_X_mul]
    apply mul_left_cancel₀ (show (k + 1 : ℤ)^2 ≠ 0 by positivity)
    have h := leg_coeff_succ (l+1) k
    push_cast at h
    linear_combination
      (l+2 : ℤ) * coeff_above l k - (2 * l + 3 : ℤ) * h + (l+1 : ℤ) * coeff_below l k

/-- Three-term recurrence for the spherical step multipliers. -/
theorem p_recur (l : ℕ) (δ : ℝ) :
    ((l : ℝ) + 2) * p (l + 2) δ =
      (2 * (l : ℝ) + 3) * Real.cos δ * p (l + 1) δ - ((l : ℝ) + 1) * p l δ := by
  have h := congrArg (aeval (Real.sin (δ / 2) ^ 2)) (shifted_recur l)
  simp only [map_mul, map_sub, aeval_X, map_add, map_ofNat, map_natCast, map_one] at h
  rw [cos_half_eq]
  unfold p leg
  linear_combination h

end Pendulum.Spherical
