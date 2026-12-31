module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Solid harmonic generating polynomial

On the unit sphere the coordinates are z real and w complex, with
z² + |w|² = 1. We take coefficients of powers of the null quadratic.
The magnetic index corresponding to coefficient j is j − l.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Polynomial
open scoped ComplexConjugate

def quad (z w : ℂ) : ℂ[X] := C w + C (2*z)*X - C (conj w)*X^2

def raw (l j : ℕ) (z w : ℂ) : ℂ := (quad z w ^ l).coeff j

private theorem quad_degree (z w : ℂ) : (quad z w).natDegree ≤ 2 := by
  unfold quad
  refine natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
  · exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem quad_power_degree (l : ℕ) (z w : ℂ) : (quad z w ^ l).natDegree ≤ 2*l :=
  (natDegree_pow_le).trans (by rw [mul_comm 2]; exact Nat.mul_le_mul_left l (quad_degree z w))

theorem raw_bottom (l : ℕ) (z w : ℂ) : raw l 0 z w = w^l := by
  simp [raw, quad, coeff_zero_eq_eval_zero]

theorem raw_top (l : ℕ) (z w : ℂ) : raw l (2*l) z w = (-conj w)^l := by
  unfold raw
  rw [mul_comm 2, coeff_pow_of_natDegree_le (quad_degree z w)]
  simp [quad, coeff_C_mul]


theorem raw_continuous (l j : ℕ) : Continuous (fun x : ℂ × ℂ => raw l j x.1 x.2) := by
  induction l generalizing j with
  | zero => simp [raw, continuous_const]
  | succ l ih =>
    simp only [raw, pow_succ, coeff_mul]
    apply continuous_finsetSum
    intro i _
    apply (ih _).mul
    simp only [quad, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul_X]
    split_ifs <;> fun_prop

private theorem quad_rotate (j : ℕ) (z w u : ℂ) (hu : u * conj u = 1) :
    (quad z (u*w)).coeff j = u * (conj u)^j * (quad z w).coeff j := by
  simp only [quad, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul_X]
  by_cases h0 : j = 0
  · subst j; simp
  by_cases h1 : j = 1
  · subst j; simp [hu]
  by_cases h2 : j = 2
  · subst j; simp [sq, ← mul_assoc, hu]
  simp [h0,h1,h2]

theorem raw_rotate (l j : ℕ) (z w u : ℂ) (hu : u * conj u = 1) :
    raw l j z (u*w) = u^l * (conj u)^j * raw l j z w := by
  induction l generalizing j with
  | zero =>
    simp only [raw, pow_zero, Polynomial.coeff_one]
    split
    · subst j; simp
    · simp
  | succ l ih =>
    simp only [raw, pow_succ (quad _ _), coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    specialize ih i.1
    unfold raw at ih
    rw [ih, quad_rotate i.2 z w u hu, ← Finset.mem_antidiagonal.mp hi, pow_add, pow_succ u]
    ring


/-- The normalization in the rotation-invariant probability measure. -/
def rawNorm (l j : ℕ) : ℝ :=
  Real.sqrt (4^l * (l.factorial:ℝ)^2 /
    ((2*(l:ℝ)+1) * j.factorial * (2*l-j).factorial))

theorem rawNorm_pos (l j : ℕ) : 0 < rawNorm l j := by
  unfold rawNorm
  positivity

/-- The normalized coefficient with index i = l²+j, 0 ≤ j ≤ 2l. -/
def harmonic (i : ℕ) (z w : ℂ) : ℂ :=
  raw i.sqrt (i - i.sqrt*i.sqrt) z w / (rawNorm i.sqrt (i - i.sqrt*i.sqrt) : ℂ)

theorem harmonic_continuous (i : ℕ) : Continuous (fun x : ℂ × ℂ => harmonic i x.1 x.2) :=
  (raw_continuous _ _).div_const _

end Pendulum.Spherical
