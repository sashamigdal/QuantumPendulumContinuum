module

public import Spherical.HarmonicPoly
public import Spherical.Latitude
public import Mathlib.Tactic.FieldSimp

/-!
# Multiplication of spherical harmonics by the height coordinate

Differentiate Q^(l+1) twice. The identity (Q')² + 4 conj(w) Q = 4
gives a three-term recurrence in degree. After normalization the two
coefficients are the entries of the same symmetric Jacobi matrix.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Polynomial
open scoped ComplexConjugate

private theorem quad_deriv (z w : ℂ) :
    derivative (quad z w) = 2 * C z - 2 * C (conj w) * X := by
  simp [quad, derivative_pow, derivative_mul, C_ofNat]
  ring

private theorem quad_square (z w : ℂ) (hs : z^2 + w*conj w = 1) :
    (derivative (quad z w))^2 + 4*C (conj w)*quad z w = 4 := by
  have h := congrArg (C : ℂ →+* ℂ[X]) hs
  simp only [map_add, map_pow, map_mul, map_one] at h
  rw [quad_deriv, quad, map_mul, C_ofNat]
  linear_combination 4*h

private theorem quad_relation (l : ℕ) (z w : ℂ) (hs : z^2 + w*conj w = 1) :
    C ((2:ℂ) * (l+1) * (2*l+1) * z) * quad z w ^ l =
      C (2*(l:ℂ)+1) * derivative (quad z w ^ (l+1)) -
        X * derivative (derivative (quad z w ^ (l+1))) +
        C (4*(l:ℂ)*(l+1)) * (X * quad z w ^ (l-1)) := by
  have hsq := quad_square z w hs
  have hdd : derivative (derivative (quad z w)) = -2 * C (conj w) := by
    rw [quad_deriv, derivative_sub, derivative_mul, derivative_mul]
    simp [derivative_mul]
  rw [derivative_pow_succ, derivative_mul, derivative_mul, derivative_C, derivative_pow, hdd]
  simp only [map_add, map_mul, map_one, C_ofNat, map_natCast, zero_mul, zero_add]
  have he : (l : ℂ[X]) * quad z w ^ (l-1) * quad z w = (l : ℂ[X]) * quad z w ^ l := by
    cases l with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ, mul_assoc]
  have h := quad_deriv z w
  linear_combination
    ((l:ℂ[X])+1)*(l:ℂ[X])*X*quad z w ^ (l-1)*hsq +
    -(2*(l:ℂ[X])+1)*(l+1)*quad z w ^ l*h -
    4*((l:ℂ[X])+1)*X*C (conj w)*he

private theorem coeff_X_deriv (f : ℂ[X]) (j : ℕ) :
    (X * derivative f).coeff j = j * f.coeff j := by
  cases j <;> simp [coeff_derivative, coeff_X_mul, mul_comm]

private theorem coeff_shift (f : ℂ[X]) (j : ℕ) :
    (X * f).coeff j = if j = 0 then 0 else f.coeff (j-1) := by
  cases j <;> simp [coeff_X_mul]

/-- Height recurrence before normalization. The lower term is absent at j=0,
and the coefficient vanishes by degree at the opposite edge. -/
theorem raw_recur (l j : ℕ) (z w : ℂ) (hs : z^2 + w*conj w = 1) :
    z * raw l j z w =
      (((j:ℂ)+1)*(2*l+1-j)/(2*(l+1)*(2*l+1))) * raw (l+1) (j+1) z w +
      2*(l:ℂ)/(2*l+1) * (if j=0 then 0 else raw (l-1) (j-1) z w) := by
  have h := congrArg (fun f : ℂ[X] => f.coeff j) (quad_relation l z w hs)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_derivative, coeff_X_deriv] at h
  rw [coeff_shift] at h
  have h₁ : (l:ℂ) + 1 ≠ 0 := by exact_mod_cast (show l+1 ≠ 0 by omega)
  have h₂ : 2*(l:ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2*l+1 ≠ 0 by omega)
  unfold raw
  field_simp
  linear_combination h

end Pendulum.Spherical
