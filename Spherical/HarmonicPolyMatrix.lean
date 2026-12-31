module

public import Spherical.HarmonicPolyRec

/-!
# The Jacobi coefficients on the generating harmonics

A degree l has slots j = 0,...,2l. The mode i = l²+j rises to slot j+1
in degree l+1, leaving the magnetic index j−l unchanged.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped ComplexConjugate

def slot (i : ℕ) := i - i.sqrt * i.sqrt

theorem slot_bound (i : ℕ) : slot i ≤ 2 * i.sqrt := by
  unfold slot
  have := Nat.sqrt_le_add i
  omega

theorem slot_up (i : ℕ) : slot (up i) = slot i + 1 := by
  unfold slot
  rw [up_sqrt]
  unfold up
  have := Nat.sqrt_le i
  rw [show (i.sqrt + 1)*(i.sqrt + 1) = i.sqrt*i.sqrt + 2*i.sqrt+1 by ring]
  omega

theorem slot_real (i : ℕ) : (slot i : ℝ) = magnetic i + i.sqrt := by
  rw [slot, Nat.cast_sub (Nat.sqrt_le i), Nat.cast_mul, magnetic]
  ring

theorem slot_edge (i : ℕ) (h : ¬ ∃ k, up k = i) :
    slot i = 0 ∨ slot i = 2*i.sqrt := by
  have e : (slot i:ℝ) * ((slot i:ℝ) - 2*i.sqrt) = 0 := by
    rw [slot_real]
    linear_combination edge i h
  rcases mul_eq_zero.mp e with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast sub_eq_zero.mp h

theorem coeff_pos (i : ℕ) : 0 < coeff i := by
  unfold coeff
  apply Real.sqrt_pos.mpr
  have hn := Nat.cast_nonneg (α := ℝ) i.sqrt
  exact div_pos (by nlinarith [magnetic_bound i]) (by positivity)

theorem rawNorm_sq (l j : ℕ) :
    rawNorm l j ^ 2 = 4^l * (l.factorial:ℝ)^2 /
      ((2*(l:ℝ)+1) * j.factorial * (2*l-j).factorial) := by
  unfold rawNorm
  rw [Real.sq_sqrt (by positivity)]

private theorem coeff_slot (i : ℕ) :
    coeff i ^ 2 =
      ((slot i:ℝ)+1) * (2*i.sqrt+1-(slot i:ℝ)) / ((2*i.sqrt+1)*(2*i.sqrt+3)) := by
  rw [coeff_sq, slot_real]
  ring

/-- The coefficient for lowering from degree l+1 to l. -/
theorem rawNorm_up (i : ℕ) :
    coeff i * rawNorm (i.sqrt+1) (slot i+1) =
      (2*((i.sqrt:ℝ)+1)/(2*i.sqrt+3)) * rawNorm i.sqrt (slot i) := by
  have h₁ := rawNorm_pos (i.sqrt+1) (slot i+1)
  have h₂ := rawNorm_pos i.sqrt (slot i)
  have hc := coeff_pos i
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, coeff_slot, rawNorm_sq, rawNorm_sq,
    show 2*(i.sqrt+1)-(slot i+1) = 2*i.sqrt-slot i+1 by have := slot_bound i; omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.cast_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, Nat.cast_sub (slot_bound i)]
  push_cast
  have h : (slot i:ℝ) ≤ 2 * i.sqrt := by exact_mod_cast slot_bound i
  have hd : 0 < 2*(i.sqrt:ℝ) - slot i + 1 := by linarith
  field_simp
  ring

/-- The coefficient for raising from degree l to l+1. -/
theorem rawNorm_down (i : ℕ) :
    coeff i * rawNorm i.sqrt (slot i) =
      (((slot i:ℝ)+1) * (2*i.sqrt+1-slot i) / (2*(i.sqrt+1)*(2*i.sqrt+1))) *
      rawNorm (i.sqrt+1) (slot i+1) := by
  apply mul_left_cancel₀ (show 2*((i.sqrt:ℝ)+1)/(2*i.sqrt+3) ≠ 0 by positivity)
  rw [mul_left_comm _ (coeff i), ← rawNorm_up, ← mul_assoc, ← sq, coeff_slot, ← mul_assoc]
  congr 1
  field_simp


theorem harmonic_eq (i : ℕ) (z w : ℂ) :
    harmonic i z w = raw i.sqrt (slot i) z w / (rawNorm i.sqrt (slot i):ℂ) := rfl

private theorem rawNorm_ne (l j : ℕ) : (rawNorm l j:ℂ) ≠ 0 := by
  exact_mod_cast (rawNorm_pos l j).ne'

theorem raw_harmonic (i : ℕ) (z w : ℂ) :
    raw i.sqrt (slot i) z w = (rawNorm i.sqrt (slot i) : ℂ) * harmonic i z w := by
  rw [harmonic_eq, mul_div_cancel₀ _ (rawNorm_ne _ _)]

private theorem raw_recur_up (i : ℕ) (z w : ℂ) (hs : z^2 + w * conj w = 1) :
    z * raw i.sqrt (slot i) z w =
      (rawNorm i.sqrt (slot i):ℂ) * ((coeff i : ℂ) * harmonic (up i) z w) +
      2*(i.sqrt:ℂ)/(2*i.sqrt+1) *
        (if slot i=0 then 0 else raw (i.sqrt-1) (slot i-1) z w) := by
  have h := congrArg (fun t : ℝ => (t : ℂ)) (rawNorm_down i)
  push_cast at h
  rw [raw_recur i.sqrt (slot i) z w hs]
  congr 1
  have hu := raw_harmonic (up i) z w
  rw [slot_up, up_sqrt] at hu
  rw [hu, ← mul_assoc, ← h]
  ring

theorem harmonic_height_up (i : ℕ) (z w : ℂ) (hs : z^2 + w * conj w = 1) :
    z * harmonic (up i) z w =
      (coeff (up i):ℂ) * harmonic (up (up i)) z w + (coeff i:ℂ) * harmonic i z w := by
  have h := congrArg (fun t : ℝ => (t : ℂ)) (rawNorm_up i)
  push_cast at h
  apply mul_left_cancel₀ (rawNorm_ne (up i).sqrt (slot (up i)))
  rw [mul_left_comm _ z, ← raw_harmonic, raw_recur_up _ _ _ hs, mul_add]
  congr 1
  rw [slot_up, up_sqrt, ite_eq_right (by omega : slot i+1 ≠ 0),
    Nat.succ_sub_one, Nat.succ_sub_one, Nat.cast_succ, raw_harmonic,
    show (2:ℂ) * (↑i.sqrt+1) + 1 = 2*(i.sqrt:ℂ)+3 by ring,
    ← mul_assoc, ← h]
  ring

theorem harmonic_height_edge (i : ℕ) (h : ¬ ∃ k, up k = i) (z w : ℂ)
    (hs : z^2 + w * conj w = 1) :
    z * harmonic i z w = (coeff i:ℂ) * harmonic (up i) z w := by
  apply mul_left_cancel₀ (rawNorm_ne i.sqrt (slot i))
  rw [mul_left_comm _ z, ← raw_harmonic, raw_recur_up _ _ _ hs]
  have e : (if slot i=0 then 0 else raw (i.sqrt-1) (slot i-1) z w) = 0 := by
    split
    · rfl
    next h₀ =>
      have he := (slot_edge i h).resolve_left h₀
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((quad_power_degree (i.sqrt-1) z w).trans_lt (by omega))
  rw [e, mul_zero, add_zero]

end Pendulum.Spherical
