module

public import Spherical.Bound

/-!
# Differences of the Legendre multipliers in the degree

Multiplication by cos Θ couples neighbouring degrees. Its commutators
with the free step are governed by the first and second differences of
pₗ = Pₗ(cos δ) in l. The first difference is at most 2δ and at most
(l+2)δ², the second at most 2δ², uniformly in l. On a fixed degree
they are (l+1)δ²/2 and −δ²/2 up to fourth order in δ.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical

/-- Eigenvalue of −Δ/4 on the degree l. -/
def lam (l : ℕ) : ℝ := (l : ℝ) * (l + 1) / 4

theorem lam_nonneg (l : ℕ) : 0 ≤ lam l := by
  unfold lam
  positivity

/-- First difference of the multipliers in the degree. -/
def dp (δ : ℝ) (l : ℕ) : ℝ := p l δ - p (l + 1) δ

/-- Second difference of the multipliers in the degree. -/
def ep (δ : ℝ) (l : ℕ) : ℝ := dp δ l - dp δ (l + 1)

/-- The transverse component pₗ − cos δ · pₗ₊₁ of the recurrence. -/
def rr (δ : ℝ) (l : ℕ) : ℝ := p l δ - Real.cos δ * p (l + 1) δ

variable {δ : ℝ}

theorem p_next (δ : ℝ) (l : ℕ) :
    p (l + 2) δ = Real.cos δ * p (l + 1) δ - ((l : ℝ) + 1) / ((l : ℝ) + 2) * rr δ l := by
  have h := p_recur l δ
  have h2 : ((l : ℝ) + 2) ≠ 0 := by positivity
  unfold rr
  field_simp
  linarith

theorem rr_next (δ : ℝ) (l : ℕ) :
    rr δ (l + 1) = Real.sin δ ^ 2 * p (l + 1) δ +
      Real.cos δ * (((l : ℝ) + 1) / ((l : ℝ) + 2)) * rr δ l := by
  have hc := Real.sin_sq_add_cos_sq δ
  rw [show rr δ (l + 1) = p (l + 1) δ - Real.cos δ * p (l + 1 + 1) δ from rfl, p_next]
  linear_combination (-p (l + 1) δ) * hc

theorem rr_zero (δ : ℝ) : rr δ 0 = Real.sin δ ^ 2 := by
  have hc := Real.sin_sq_add_cos_sq δ
  rw [rr, p_zero, p_one]
  linarith

theorem rr_energy (δ : ℝ) (l : ℕ) :
    Real.sin δ ^ 2 * p (l + 1) δ ^ 2 + rr δ l ^ 2 ≤ Real.sin δ ^ 2 := by
  have hc := Real.sin_sq_add_cos_sq δ
  induction l with
  | zero =>
    rw [rr_zero, p_one]
    have e : Real.sin δ ^ 2 * Real.cos δ ^ 2 + (Real.sin δ ^ 2) ^ 2 = Real.sin δ ^ 2 := by
      linear_combination (Real.sin δ ^ 2) * hc
    exact e.le
  | succ l ih =>
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    set w := ((l : ℝ) + 1) / ((l : ℝ) + 2) with hw
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have hw1 : w ≤ 1 := by
      rw [hw, div_le_one (by positivity)]
      linarith
    have e : Real.sin δ ^ 2 * p (l + 1 + 1) δ ^ 2 + rr δ (l + 1) ^ 2 =
        Real.sin δ ^ 2 * p (l + 1) δ ^ 2 + w ^ 2 * rr δ l ^ 2 := by
      rw [rr_next, p_next]
      linear_combination (Real.sin δ ^ 2 * p (l + 1) δ ^ 2 + w ^ 2 * rr δ l ^ 2) * hc
    rw [e]
    have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
    nlinarith [mul_le_mul_of_nonneg_right hw2 (sq_nonneg (rr δ l))]

section Range
variable (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
include hδ hd

omit hδ in
theorem delta_le_one : δ ≤ 1 := by linarith [Real.pi_le_four]

theorem sin_pos' : 0 < Real.sin δ :=
  Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])

theorem cos_nonneg' : 0 ≤ Real.cos δ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

omit hδ hd in
theorem one_sub_cos_le : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

omit hδ hd in
theorem sin_sq_le : Real.sin δ ^ 2 ≤ δ ^ 2 := Real.sin_sq_le_sq

theorem rr_abs_le (l : ℕ) : |rr δ l| ≤ Real.sin δ := by
  have h := rr_energy δ l
  have hy := sin_pos' hδ hd
  have h2 : rr δ l ^ 2 ≤ Real.sin δ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.sin δ)) (sq_nonneg (p (l + 1) δ))]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem p_le_one' (l : ℕ) : |p l δ| ≤ 1 := p_abs_le_one l δ hδ hd

theorem rr_abs_lin (l : ℕ) : |rr δ l| ≤ ((l : ℝ) + 1) * Real.sin δ ^ 2 := by
  have hx := cos_nonneg' hδ hd
  have hx1 := Real.cos_le_one δ
  induction l with
  | zero =>
    rw [rr_zero, abs_of_nonneg (sq_nonneg _)]
    simp
  | succ l ih =>
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    set w := ((l : ℝ) + 1) / ((l : ℝ) + 2) with hw
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have hw1 : w ≤ 1 := by
      rw [hw, div_le_one (by positivity)]
      linarith
    have hp := p_le_one' hδ hd (l + 1)
    rw [rr_next]
    have h1 : |Real.sin δ ^ 2 * p (l + 1) δ| ≤ Real.sin δ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) hp
    have h2 : |Real.cos δ * w * rr δ l| ≤ |rr δ l| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx hw0)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
    push_cast
    linarith [abs_add_le (Real.sin δ ^ 2 * p (l + 1) δ) (Real.cos δ * w * rr δ l)]

omit hδ hd in
theorem dp_eq (l : ℕ) : dp δ l = rr δ l - (1 - Real.cos δ) * p (l + 1) δ := by
  unfold dp rr
  ring

theorem one_sub_cos_mul_le (l : ℕ) : |(1 - Real.cos δ) * p (l + 1) δ| ≤ δ ^ 2 / 2 := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one δ))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Real.cos_le_one δ))
    (p_le_one' hδ hd _)).trans (one_sub_cos_le (δ := δ))

/-- The first difference is of order δ uniformly in the degree. -/
theorem dp_abs_le (l : ℕ) : |dp δ l| ≤ 2 * δ := by
  have h1 := rr_abs_le hδ hd l
  have h2 := one_sub_cos_mul_le hδ hd l
  have h3 : Real.sin δ ≤ δ := Real.sin_le hδ.le
  have h4 := delta_le_one hd
  rw [dp_eq (δ := δ)]
  have h5 := abs_sub (rr δ l) ((1 - Real.cos δ) * p (l + 1) δ)
  nlinarith

/-- The first difference is of order (l+2)δ². -/
theorem dp_abs_lin (l : ℕ) : |dp δ l| ≤ ((l : ℝ) + 2) * δ ^ 2 := by
  have h1 := rr_abs_lin hδ hd l
  have h2 := one_sub_cos_mul_le hδ hd l
  have h3 := sin_sq_le (δ := δ)
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [dp_eq (δ := δ)]
  have h5 := abs_sub (rr δ l) ((1 - Real.cos δ) * p (l + 1) δ)
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ (l : ℝ) + 1)]

/-- The second difference is of order δ² uniformly in the degree. -/
theorem ep_abs_le (l : ℕ) : |ep δ l| ≤ 2 * δ ^ 2 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hr := p_recur l δ
  have e : ((l : ℝ) + 2) * ep δ l =
      dp δ l - (2 * (l : ℝ) + 3) * ((1 - Real.cos δ) * p (l + 1) δ) := by
    unfold ep dp
    linear_combination hr
  have h1 := dp_abs_lin hδ hd l
  have h2 := one_sub_cos_mul_le hδ hd l
  have h3 : |((l : ℝ) + 2) * ep δ l| ≤ ((l : ℝ) + 2) * (2 * δ ^ 2) := by
    rw [e]
    have h4 := abs_sub (dp δ l) ((2 * (l : ℝ) + 3) * ((1 - Real.cos δ) * p (l + 1) δ))
    have h5 : |(2 * (l : ℝ) + 3) * ((1 - Real.cos δ) * p (l + 1) δ)| ≤
        (2 * (l : ℝ) + 3) * (δ ^ 2 / 2) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (l : ℝ) + 3)]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [sq_nonneg δ]
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (l : ℝ) + 2)] at h3
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The first difference is (l+1)δ²/2 up to the fourth order in δ. -/
theorem dp_expand (l : ℕ) : |dp δ l - ((l : ℝ) + 1) * δ ^ 2 / 2| ≤ ((l : ℝ) + 2) ^ 4 * δ ^ 4 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hq := sin_quadratic δ
  set s := Real.sin (δ / 2) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hτ : 0 ≤ δ ^ 2 := sq_nonneg _
  rcases le_or_gt (((l : ℝ) + 1) * ((l : ℝ) + 2) * s) 1 with h | h
  · have hl : (l : ℝ) * ((l : ℝ) + 1) * s ≤ 1 := by
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_right (by nlinarith) hs0
    have h1 := leg_remainder l s hs0 hl
    have h2 := leg_remainder (l + 1) s hs0 (by push_cast; linarith)
    push_cast at h2
    have e : dp δ l = leg l s - leg (l + 1) s := rfl
    have hA : ((l : ℝ) + 1) * ((l : ℝ) + 2) * s ≤ ((l : ℝ) + 1) * ((l : ℝ) + 2) * (δ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hA2 : (((l : ℝ) + 1) * ((l : ℝ) + 2) * s) ^ 2 ≤
        (((l : ℝ) + 1) * ((l : ℝ) + 2) * (δ ^ 2 / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    have hB : ((l : ℝ) * ((l : ℝ) + 1) * s) ^ 2 ≤ (((l : ℝ) + 1) * ((l : ℝ) + 2) * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith) hs0) 2
    have hC : (((l : ℝ) + 1) * ((l : ℝ) + 2) * (δ ^ 2 / 4)) ^ 2 ≤
        ((l : ℝ) + 2) ^ 4 * δ ^ 4 / 16 := by
      have : ((l : ℝ) + 1) * ((l : ℝ) + 2) ≤ ((l : ℝ) + 2) ^ 2 := by nlinarith
      have h3 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ δ ^ 2 / 4)) 2
      calc _ ≤ (((l : ℝ) + 2) ^ 2 * (δ ^ 2 / 4)) ^ 2 := h3
        _ = ((l : ℝ) + 2) ^ 4 * δ ^ 4 / 16 := by ring
    have hD : ((l : ℝ) + 1) * δ ^ 4 ≤ ((l : ℝ) + 2) ^ 4 * δ ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg ((l : ℝ) + 2), sq_nonneg ((l : ℝ) + 1)]
    have hE : 0 ≤ ((l : ℝ) + 1) * (δ ^ 2 / 4 - s) := mul_nonneg (by linarith) hq.1
    have hF : ((l : ℝ) + 1) * (δ ^ 2 / 4 - s) ≤ ((l : ℝ) + 1) * (δ ^ 4 / 48) :=
      mul_le_mul_of_nonneg_left hq.2 (by linarith)
    rw [e, abs_le]
    constructor <;> nlinarith
  · have h1 := dp_abs_lin hδ hd l
    have hA : ((l : ℝ) + 1) * ((l : ℝ) + 2) * s ≤ ((l : ℝ) + 2) ^ 2 * (δ ^ 2 / 4) := by
      calc _ ≤ ((l : ℝ) + 2) ^ 2 * s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hs0
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hB : 4 < ((l : ℝ) + 2) ^ 2 * δ ^ 2 := by linarith
    have hC : 2 * ((l : ℝ) + 2) * δ ^ 2 ≤ ((l : ℝ) + 2) ^ 4 * δ ^ 4 := by
      have h2 : 0 ≤ ((l : ℝ) + 2) * δ ^ 2 := by positivity
      have h3 : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hB.le h2,
        mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ((l : ℝ) + 2) ^ 3 * δ ^ 4)]
    have h4 := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith

/-- The second difference is −δ²/2 up to the fourth order in δ. -/
theorem ep_expand (l : ℕ) : |ep δ l + δ ^ 2 / 2| ≤ 2 * ((l : ℝ) + 3) ^ 4 * δ ^ 4 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h1 := dp_expand hδ hd l
  have h2 := dp_expand hδ hd (l + 1)
  push_cast at h2
  have e : ep δ l + δ ^ 2 / 2 = (dp δ l - ((l : ℝ) + 1) * δ ^ 2 / 2) -
      (dp δ (l + 1) - ((l : ℝ) + 1 + 1) * δ ^ 2 / 2) := by
    unfold ep
    ring
  rw [e]
  have h3 := abs_sub (dp δ l - ((l : ℝ) + 1) * δ ^ 2 / 2)
    (dp δ (l + 1) - ((l : ℝ) + 1 + 1) * δ ^ 2 / 2)
  have h4 : ((l : ℝ) + 2) ^ 4 * δ ^ 4 ≤ ((l : ℝ) + 3) ^ 4 * δ ^ 4 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by positivity)
  have h5 : ((l : ℝ) + 1 + 2) ^ 4 = ((l : ℝ) + 3) ^ 4 := by ring
  rw [h5] at h2
  linarith

/-- The free step differs from the identity by at most 2λδ² on the degree l. -/
theorem one_sub_p_le (l : ℕ) : |1 - p l δ| ≤ 2 * lam l * δ ^ 2 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hq := sin_quadratic δ
  set s := Real.sin (δ / 2) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hls : (l : ℝ) * ((l : ℝ) + 1) * s ≤ (l : ℝ) * ((l : ℝ) + 1) * (δ ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold lam
  rcases le_or_gt ((l : ℝ) * ((l : ℝ) + 1) * s) 1 with h | h
  · obtain ⟨h1, h2⟩ := p_low l δ h
    have h3 : 0 ≤ (l : ℝ) * ((l : ℝ) + 1) * s := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · have hp := abs_le.mp (p_le_one' hδ hd l)
    rw [abs_le]
    constructor <;> nlinarith

/-- The pair of free steps against the generator on the degree l. -/
theorem p_sq_expand (l : ℕ) :
    |p l δ ^ 2 - 1 + 2 * δ ^ 2 * lam l| ≤ 3 * (1 + lam l) ^ 2 * δ ^ 4 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hq := sin_quadratic δ
  have hlam := lam_nonneg l
  set s := Real.sin (δ / 2) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  rcases le_or_gt ((l : ℝ) * ((l : ℝ) + 1) * s) 1 with h | h
  · obtain ⟨h1, h2⟩ := p_pair_remainder l δ h
    have e : (l : ℝ) * ((l : ℝ) + 1) = 4 * lam l := by unfold lam; ring
    rw [e] at h1 h2
    have h3 : 0 ≤ lam l * δ ^ 4 := by positivity
    have h4 : 0 ≤ lam l ^ 2 * δ ^ 4 := by positivity
    have h5 : 0 ≤ δ ^ 4 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · have hls : (l : ℝ) * ((l : ℝ) + 1) * s ≤ lam l * δ ^ 2 := by
      unfold lam
      calc _ ≤ (l : ℝ) * ((l : ℝ) + 1) * (δ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have h1 : 1 < lam l * δ ^ 2 := lt_of_lt_of_le h hls
    have hp := abs_le.mp (p_le_one' hδ hd l)
    have hp2 : p l δ ^ 2 ≤ 1 := by nlinarith
    have hp0 : 0 ≤ p l δ ^ 2 := sq_nonneg _
    have h6 : lam l * δ ^ 2 ≤ (lam l * δ ^ 2) ^ 2 := by nlinarith
    have h7 : (lam l * δ ^ 2) ^ 2 ≤ (1 + lam l) ^ 2 * δ ^ 4 := by
      have : (lam l * δ ^ 2) ^ 2 = lam l ^ 2 * δ ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith

end Range

end Pendulum.Sphere
