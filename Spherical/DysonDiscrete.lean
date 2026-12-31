module

public import Spherical.Step

/-!
# The discrete Dyson expansion

The free pair R and the perturbed pair P are contractions, with
P = R + h D. We expand at the first occurrence of the defect D as it
acts on the input. The error after retaining fewer than m defects has
a binomial bound, uniform on bounded time intervals.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset Filter Topology ContinuousLinearMap

/-- The partial expansion in which strictly fewer than m factors are defects. -/
def discrete (R D : Op) (h : ℝ) : ℕ → ℕ → Modes → Modes
  | 0, _, _ => 0
  | m+1, r, x => (R^r) x + h • ∑ i ∈ range r, discrete R D h m (r-1-i) (D ((R^i) x))

theorem discrete_one (R D : Op) (h : ℝ) (r : ℕ) (x : Modes) :
    discrete R D h 1 r x = (R^r) x := by simp [discrete]

variable {P R D : Op} {h C : ℝ}

/-- Telescoping by the first defect gives an exact expansion, with no
commutation requirement on the factors. -/
theorem first_defect (he : P = R + h • D) (r : ℕ) (x : Modes) :
    (P^r) x = (R^r) x + h • ∑ i ∈ range r, (P^(r-1-i)) (D ((R^i) x)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [pow_succ P, mul_apply_eq_comp, show P x = R x + h • D x by rw [he]; rfl,
      map_add, map_smul_of_tower, ih, pow_succ R, mul_apply_eq_comp,
      sum_range_succ', smul_add, ← add_assoc]
    simp only [show r+1-1-0 = r by omega, pow_zero,
      show ∀ i : ℕ, r+1-1-(i+1) = r-1-i by intro i; omega, pow_succ R, mul_apply_eq_comp]
    rfl

private theorem binomial_sum (r m : ℕ) :
    ∑ i ∈ range r, ((r-1-i).choose m : ℝ) = (r.choose (m+1) : ℝ) := by
  rw [sum_range_reflect (fun i => (i.choose m : ℝ))]
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- The count of possible positions of the m retained defects controls the
error. The unexpanded power to the left has norm at most one. -/
theorem discrete_error (hP : ‖P‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (he : P = R + h • D) (hh : 0 ≤ h) (hD : ‖D‖ ≤ C) (m r : ℕ) (x : Modes) :
    ‖(P^r) x - discrete R D h m r x‖ ≤ (r.choose m : ℝ) * (h*C)^m * ‖x‖ := by
  have hC := (norm_nonneg D).trans hD
  induction m generalizing r x with
  | zero =>
    simp only [discrete, sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact contraction (power_bound hP _) _
  | succ m ih =>
    rw [first_defect he, discrete, add_sub_add_left_eq_sub, ← smul_sub, ← sum_sub_distrib,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc
      _ ≤ h * ∑ i ∈ range r, ((r-1-i).choose m : ℝ) * (h*C)^m * (C * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ ?_) hh
        intro i _
        refine (ih _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact (D.le_opNorm _).trans (mul_le_mul hD (contraction (power_bound hR i) x)
          (norm_nonneg _) hC)
      _ = _ := by rw [← sum_mul, ← sum_mul, binomial_sum]; ring

/-- A factorial bound independent of the mesh, at times r h at most B. -/
theorem discrete_tail (hP : ‖P‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (he : P = R + h • D) (hh : 0 ≤ h) (hD : ‖D‖ ≤ C) (m r : ℕ) (x : Modes)
    {B : ℝ} (hr : (r : ℝ) * h ≤ B) :
    ‖(P^r) x - discrete R D h m r x‖ ≤ (B*C)^m / m.factorial * ‖x‖ := by
  have hC := (norm_nonneg D).trans hD
  apply (discrete_error hP hR he hh hD m r x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (r:ℝ)^m / m.factorial * (h*C)^m :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = ((r:ℝ)*h*C)^m / m.factorial := by rw [div_mul_eq_mul_div, ← mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

theorem discrete_bound (hP : ‖P‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (he : P = R + h • D) (hh : 0 ≤ h) (hD : ‖D‖ ≤ C) (m r : ℕ) (x : Modes)
    {B : ℝ} (hr : (r : ℝ) * h ≤ B) :
    ‖discrete R D h m r x‖ ≤ (1 + (B*C)^m / m.factorial) * ‖x‖ := by
  have ht := discrete_tail hP hR he hh hD m r x hr
  have hp := contraction (power_bound hP r) x
  linarith only [norm_sub_norm_le (discrete R D h m r x) ((P^r) x), ht, hp,
    norm_sub_rev (discrete R D h m r x) ((P^r) x)]

end Pendulum.Spherical
