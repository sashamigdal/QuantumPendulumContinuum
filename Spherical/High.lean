module

public import Spherical.Legendre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the Legendre multipliers of the free walk

We need a uniform gap past the first angular scale and a bound on
`l δ p_l²`. The argument below uses only the three-term recurrence.
It trades the sharp Bernstein constants of §S38.6 for elementary ones.

Write `x = cos δ`, `y = sin δ` and `q_l = p_{l-1} - x p_l`.
The energy `y² p_l² + q_l²` decreases. Its accumulated loss before
`l sin δ` reaches one gives the uniform gap. The Jacobi energy of the
orthonormalized recurrence controls all the remaining degrees.
-/

noncomputable section
namespace Pendulum.Spherical

private structure WalkSeq where
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 < y
  circle : x ^ 2 + y ^ 2 = 1
  v : ℕ → ℝ
  zero : v 0 = 1
  one : v 1 = x
  recur (l : ℕ) : ((l : ℝ) + 2) * v (l + 2) =
    (2 * (l : ℝ) + 3) * x * v (l + 1) - ((l : ℝ) + 1) * v l

namespace WalkSeq

variable (a : WalkSeq)

private def q : ℕ → ℝ
  | 0 => 0
  | l + 1 => a.v l - a.x * a.v (l + 1)

private def w (l : ℕ) : ℝ := (l : ℝ) / (l + 1)

private theorem w_nonneg (l : ℕ) : 0 ≤ w l := by unfold w; positivity

private theorem w_le (l : ℕ) : w l ≤ 1 := by
  unfold w
  exact (div_le_one (by positivity : (0:ℝ) < l + 1)).2 (by linarith)

private theorem v_next (l : ℕ) : a.v (l+1) = a.x * a.v l - w l * a.q l := by
  cases l with
  | zero => simp [a.zero, a.one, q]
  | succ l =>
    simp only [q, w, Nat.cast_succ]
    have h := a.recur l
    field_simp
    linarith

private theorem q_next (l : ℕ) :
    a.q (l + 1) = a.y^2 * a.v l + a.x * w l * a.q l := by
  rw [q, a.v_next]
  linear_combination -a.v l * a.circle

private def energy (l : ℕ) : ℝ := a.y^2 * a.v l ^ 2 + a.q l ^ 2

private theorem energy_step (l : ℕ) :
    a.energy (l+1) + (1 - w l ^ 2) * a.q l ^ 2 = a.energy l := by
  unfold energy
  rw [a.q_next, a.v_next]
  linear_combination (a.y^2 * a.v l ^ 2 + w l ^ 2 * a.q l ^ 2) * a.circle

private theorem energy_decr (l : ℕ) : a.energy (l+1) ≤ a.energy l := by
  have hw : 0 ≤ 1 - w l ^ 2 := by nlinarith [w_nonneg l, w_le l]
  linarith [a.energy_step l, mul_nonneg hw (sq_nonneg (a.q l))]

private theorem energy_le (l : ℕ) : a.energy l ≤ a.y^2 := by
  induction l with
  | zero => simp [energy, a.zero, q]
  | succ l ih => exact (a.energy_decr l).trans ih

private theorem v_sq_le (l : ℕ) : a.v l ^ 2 ≤ 1 := by
  have h := a.energy_le l
  unfold energy at h
  exact le_of_mul_le_mul_left (by linarith [sq_nonneg (a.q l)]) (pow_pos a.hy 2)

private theorem x_le : a.x ≤ 1 := by nlinarith [a.circle, sq_nonneg a.y]

private theorem q_le (l : ℕ) : a.q l ≤ l * a.y ^ 2 := by
  induction l with
  | zero => simp [q]
  | succ l ih =>
    have hv : a.v l ≤ 1 := by nlinarith [a.v_sq_le l]
    have h₁ : a.x * w l ≤ 1 := by
      simpa using mul_le_mul a.x_le (w_le l) (w_nonneg l) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_left ih (mul_nonneg a.hx (w_nonneg l))
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (l:ℝ)*a.y^2)
    rw [a.q_next, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg a.y)]

private theorem v_leading (l : ℕ) :
    1 - l * ((l:ℝ) + 1) * a.y ^ 2 / 2 ≤ a.v l := by
  induction l with
  | zero => simp [a.zero]
  | succ l ih =>
    have hv : a.v l ≤ 1 := by nlinarith [a.v_sq_le l]
    have hx : 1 - a.x ≤ a.y^2 := by nlinarith [a.hx, a.x_le, a.circle]
    have h₁ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr a.x_le)
    have h₂ := mul_le_mul_of_nonneg_left (a.q_le l) (w_nonneg l)
    have h₃ := mul_le_mul_of_nonneg_right (w_le l) (by positivity : 0 ≤ (l:ℝ)*a.y^2)
    rw [a.v_next, Nat.cast_succ]
    linarith

/-- Before the first angular scale the transverse component accumulates
at least a quarter of its maximal growth. -/
private theorem q_lower (l : ℕ) (hl : (l:ℝ)^2 * a.y^2 ≤ 1/4) :
    ((l:ℝ) + 1) * a.y^2 / 4 ≤ a.q (l+1) := by
  induction l with
  | zero =>
    rw [a.q_next, q, a.zero]
    norm_num
    nlinarith [sq_nonneg a.y]
  | succ l ih =>
    have h₀ : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_succ] at hl ⊢
    have h₁ : ((l:ℝ)+1) * a.y^2 ≤ 1/4 := by
      have h := mul_le_mul_of_nonneg_right
        (by nlinarith : (l:ℝ)+1 ≤ ((l:ℝ)+1)^2) (sq_nonneg a.y)
      linarith
    have hh := ih (by
      have h := mul_le_mul_of_nonneg_right
        (by nlinarith : (l:ℝ)^2 ≤ ((l:ℝ)+1)^2) (sq_nonneg a.y)
      linarith)
    have hv : 3/4 ≤ a.v (l+1) := by
      have h := a.v_leading (l+1)
      rw [Nat.cast_succ] at h
      linarith
    have hx : 1 - a.x ≤ a.y^2 := by nlinarith [a.hx, a.x_le, a.circle]
    have hn : (l:ℝ) * a.x ≥ (l:ℝ) - 1/4 := by
      linarith [mul_le_mul_of_nonneg_left hx h₀, sq_nonneg a.y]
    have hw : (l:ℝ) ≤ w (l+1) * ((l:ℝ)+1) := by
      unfold w
      rw [Nat.cast_succ]
      field_simp
      nlinarith
    have hxw : (l:ℝ) - 1/4 ≤ a.x * w (l+1) * ((l:ℝ)+1) := by
      linarith [mul_le_mul_of_nonneg_left hw a.hx]
    rw [a.q_next (l+1)]
    linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg a.y),
      mul_le_mul_of_nonneg_left hh (mul_nonneg a.hx (w_nonneg (l+1))),
      mul_le_mul_of_nonneg_right hxw (sq_nonneg a.y), sq_nonneg a.y]

private theorem energy_loss (l : ℕ) (hl : (l:ℝ)^2 * a.y^2 ≤ 1/4) :
    a.energy (l+2) + (2 * (l:ℝ) + 1) * a.y^2 * a.y^2 / 64 ≤ a.energy (l+1) := by
  have h₀ : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have h₁ : 0 ≤ 1 - w (l+1)^2 := by nlinarith [w_nonneg (l+1), w_le (l+1)]
  have h₂ := pow_le_pow_left₀ (by positivity) (a.q_lower l hl) 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₁
  have hw : 2 * (l:ℝ) + 1 ≤ 4 * (1 - w (l+1)^2) * ((l:ℝ)+1)^2 := by
    unfold w
    rw [Nat.cast_succ]
    field_simp
    nlinarith [show 0 ≤ (l:ℝ)^3 by positivity]
  have h₄ := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ a.y^2 * a.y^2)
  linarith [a.energy_step (l+1)]

private theorem energy_gap (l : ℕ) :
    a.energy (l+1) + min ((l:ℝ)^2 * a.y^2) (1/4) * a.y^2 / 64 ≤ a.y^2 := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, min_eq_left (by norm_num : (0:ℝ) ≤ 1/4), zero_div, add_zero]
    exact a.energy_le 1
  | succ l ih =>
    by_cases h : (l:ℝ)^2 * a.y^2 ≤ 1/4
    · rw [min_eq_left h] at ih
      have hm := mul_le_mul_of_nonneg_right
        (min_le_left (((l+1:ℕ):ℝ)^2 * a.y^2) (1/4)) (sq_nonneg a.y)
      rw [Nat.cast_succ] at hm ⊢
      linarith [a.energy_loss l h]
    · rw [min_eq_right (le_of_not_ge h)] at ih
      have hm := mul_le_mul_of_nonneg_right
        (min_le_right (((l+1:ℕ):ℝ)^2 * a.y^2) (1/4)) (sq_nonneg a.y)
      linarith [a.energy_decr (l+1)]

private theorem v_gap (l : ℕ) (h : 1/4 ≤ (l:ℝ)^2 * a.y^2) :
    a.v (l+1)^2 ≤ 1 - 1/256 := by
  have he := a.energy_gap l
  rw [min_eq_right h] at he
  unfold energy at he
  exact le_of_mul_le_mul_left (by linarith [sq_nonneg (a.q (l+1))]) (pow_pos a.hy 2)

/-- Jacobi energy for the pair of degrees `l, l+1`, written in the
normalization `P_l(1) = 1`. -/
private def J (l : ℕ) : ℝ :=
  ((l:ℝ)+1)^2/(2*l+1) * a.v (l+1)^2 + ((l:ℝ)+1)^2/(2*l+3) * a.v l^2 -
    ((l:ℝ)+1) * a.x * a.v (l+1) * a.v l

private theorem J_decr (l : ℕ) : a.J (l+1) ≤ a.J l := by
  have h₁ : ((l:ℝ)+2)^2 / (2*l+3) * a.v (l+2)^2 -
      ((l:ℝ)+2) * a.x * a.v (l+2) * a.v (l+1) =
      ((l:ℝ)+1)^2 / (2*l+3) * a.v l^2 - ((l:ℝ)+1)*a.x*a.v (l+1)*a.v l := by
    field_simp
    linear_combination (((l:ℝ)+2)*a.v (l+2) - ((l:ℝ)+1)*a.v l) * a.recur l
  have h₂ : ((l:ℝ)+2)^2 / (2*l+5) ≤ ((l:ℝ)+1)^2 / (2*l+1) := by
    field_simp
    linarith
  unfold J
  rw [Nat.cast_succ, show (l:ℝ)+1+1 = l+2 by ring,
    show 2*((l:ℝ)+1)+1 = 2*l+3 by ring, show 2*((l:ℝ)+1)+3 = 2*l+5 by ring]
  linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (a.v (l+1)))]

private theorem J_square (l : ℕ) :
    4 * a.J l =
      (2 * ((l:ℝ)+1) * a.q (l+1) - a.x * a.v (l+1)) ^ 2 / (2*l+3) +
      ((2*(l:ℝ)+3) * a.y^2 + 1/(2*l+1)) * a.v (l+1)^2 := by
  unfold J
  rw [q]
  field_simp
  linear_combination - (2*(l:ℝ)+3)^2 * (2*(l:ℝ)+1) * a.v (l+1)^2 * a.circle

private theorem J_lower (l : ℕ) :
    2 * ((l:ℝ)+1) * a.y^2 * a.v (l+1)^2 ≤ 4 * a.J l := by
  rw [a.J_square]
  have h₁ : 0 ≤ (2 * ((l:ℝ)+1) * a.q (l+1) - a.x * a.v (l+1)) ^ 2 / (2*l+3) := by
    positivity
  have h₂ : 0 ≤ (a.y^2 + 1/(2*(l:ℝ)+1)) * a.v (l+1)^2 := by positivity
  linarith

private theorem J_at_scale (l : ℕ) (h₁ : 1 ≤ ((l:ℝ)+1) * a.y) (h₂ : ((l:ℝ)+1) * a.y ≤ 2) :
    4 * a.J l ≤ 32 * a.y := by
  have hy := a.hy
  have hn : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hq : a.q (l+1)^2 ≤ a.y^2 := by
    have h := a.energy_le (l+1)
    unfold energy at h
    linarith [show 0 ≤ a.y^2 * a.v (l+1)^2 by positivity]
  have hq' : (2 * ((l:ℝ)+1) * a.q (l+1))^2 ≤ 16 := by
    have h := mul_le_mul_of_nonneg_left hq (sq_nonneg (2*((l:ℝ)+1)))
    have h' := pow_le_pow_left₀ (by positivity) h₂ 2
    linarith
  have hx : (a.x * a.v (l+1))^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [a.circle, sq_nonneg a.y])).trans
      (a.v_sq_le _)
  have hu : (2 * ((l:ℝ)+1) * a.q (l+1) - a.x * a.v (l+1)) ^ 2 / (2*l+3) ≤ 17*a.y := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*l+3)]
    linarith [sq_nonneg (2 * ((l:ℝ)+1) * a.q (l+1) + a.x * a.v (l+1))]
  have hh : 1 / (2*(l:ℝ)+1) ≤ a.y := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*l+1)]
    linarith [mul_nonneg hn hy.le]
  have ht : (2*(l:ℝ)+3) * a.y^2 ≤ 6 * a.y := by
    linarith [mul_le_mul_of_nonneg_right h₂ hy.le,
      show 0 ≤ (l:ℝ) * a.y ^ 2 by positivity]
  have hv := mul_le_mul_of_nonneg_left (a.v_sq_le (l+1))
    (by positivity : 0 ≤ (2*(l:ℝ)+3) * a.y^2 + 1/(2*l+1))
  rw [a.J_square]
  linarith

private theorem J_high (l : ℕ) (h : 1 ≤ ((l:ℝ)+1) * a.y) : 4 * a.J l ≤ 32 * a.y := by
  have hy : a.y ≤ 1 := by nlinarith [a.circle, sq_nonneg a.x]
  induction l with
  | zero => exact a.J_at_scale 0 h (by simpa using hy.trans (by norm_num : (1:ℝ) ≤ 2))
  | succ l ih =>
    by_cases hl : 1 ≤ ((l:ℝ)+1) * a.y
    · linarith [a.J_decr l, ih hl]
    · exact a.J_at_scale (l+1) h (by rw [Nat.cast_succ]; linarith)

private theorem v_decay (l : ℕ) : (l:ℝ) * a.y * a.v l ^ 2 ≤ 16 := by
  have hy := a.hy
  cases l with
  | zero => norm_num
  | succ l =>
    rw [Nat.cast_succ]
    by_cases h : 1 ≤ ((l:ℝ)+1) * a.y
    · exact le_of_mul_le_mul_left (by linarith [a.J_lower l, a.J_high l h]) hy
    · linarith [mul_le_mul_of_nonneg_left (a.v_sq_le (l+1))
        (by positivity : 0 ≤ ((l:ℝ)+1) * a.y)]

end WalkSeq

private def walk (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) : WalkSeq where
  x := Real.cos δ
  y := Real.sin δ
  hx := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  hy := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  circle := by linarith [Real.sin_sq_add_cos_sq δ]
  v := fun l => p l δ
  zero := p_zero δ
  one := p_one δ
  recur := fun l => p_recur l δ

@[expose] public section

/-- Every free-walk multiplier is contractive in the angular range of §S38.6. -/
theorem p_abs_le_one (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    |p l δ| ≤ 1 := by
  have h : p l δ ^ 2 ≤ 1 := (walk δ hδ hd).v_sq_le l
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Uniform separation from both endpoints ±1 above the small-degree range.
The constant suffices for the limit and does not seek Bernstein's sharp bound. -/
theorem p_high_gap (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
    (hl : 1 < (l:ℝ) * (l+1) * Real.sin (δ / 2) ^ 2) : (p l δ)^2 ≤ 1 - 1/256 := by
  have hc : 0 ≤ Real.cos δ := (walk δ hδ hd).hx
  have hs : 2 * Real.sin (δ/2)^2 ≤ Real.sin δ ^ 2 := by
    nlinarith [cos_half_eq δ, Real.sin_sq_add_cos_sq δ, Real.cos_le_one δ]
  cases l with
  | zero => norm_num at hl
  | succ l =>
    rw [Nat.cast_succ] at hl
    have hn : (1:ℝ) ≤ l := by
      cases l with
      | zero => norm_num at hl; linarith [cos_half_eq δ]
      | succ l => rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) l]
    have hn' : ((l:ℝ)+1) * (l+1+1:ℝ) ≤ 6 * (l:ℝ)^2 := by nlinarith
    have h : 1/4 ≤ (l:ℝ)^2 * Real.sin δ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (Real.sin (δ/2))),
        mul_le_mul_of_nonneg_left hs (sq_nonneg (l:ℝ))]
    exact (walk δ hδ hd).v_gap l h

/-- Squared multipliers decay at least as fast as `1/(l δ)` uniformly.
This version also covers degree zero without a division. -/
theorem p_high_decay (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    (l:ℝ) * δ * (p l δ)^2 ≤ 32 := by
  have hv : (l:ℝ) * Real.sin δ * (p l δ)^2 ≤ 16 := (walk δ hδ hd).v_decay l
  have hs : δ ≤ 2 * Real.sin δ := by
    have h₁ := Real.mul_le_sin hδ.le (show δ ≤ Real.pi / 2 by linarith)
    have h₂ : 1/2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_le_four])
    linarith [mul_le_mul_of_nonneg_right h₂ hδ.le]
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (l:ℝ) * (p l δ)^2)]


/-- Neighboring multipliers differ by at most two angular increments, and
by only order δ² on any fixed harmonic. -/
theorem p_diff (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    |p (l+1) δ - p l δ| ≤ 2*δ ∧
    |p (l+1) δ - p l δ| ≤ ((l:ℝ)+1)*δ^2 := by
  let a := walk δ hδ hd
  have hxy : a.y ≤ δ := (Real.sin_lt hδ).le
  have hy := a.hy
  have hx : |a.x-1| ≤ a.y^2 := by
    rw [abs_of_nonpos (by linarith [a.x_le] : a.x-1 ≤ 0)]
    nlinarith [a.circle, a.hx, a.x_le]
  have hv (n : ℕ) : |a.v n| ≤ 1 := p_abs_le_one n δ hδ hd
  have hq (n : ℕ) : |a.q n| ≤ (n:ℝ) * a.y^2 := by
    induction n with
    | zero => simp [WalkSeq.q]
    | succ n ih =>
      rw [a.q_next, Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a.y),
        abs_of_nonneg (mul_nonneg a.hx (WalkSeq.w_nonneg n))]
      have h₁ : a.x * WalkSeq.w n ≤ 1 := by
        simpa using mul_le_mul a.x_le (WalkSeq.w_le n) (WalkSeq.w_nonneg n) zero_le_one
      linarith [mul_le_mul_of_nonneg_left (hv n) (sq_nonneg a.y),
        mul_le_of_le_one_left (abs_nonneg (a.q n)) h₁]
  have he : |a.q l| ≤ a.y := by
    have hh := a.energy_le l
    unfold WalkSeq.energy at hh
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith [show 0 ≤ a.y^2 * a.v l^2 by positivity]) hy.le
  have hb : |a.v (l+1) - a.v l| ≤ a.y^2 + |a.q l| := by
    rw [a.v_next, sub_right_comm, ← sub_one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (WalkSeq.w_nonneg l)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans hx)
      (mul_le_of_le_one_left (abs_nonneg _) (WalkSeq.w_le _))
  change |a.v (l+1) - a.v l| ≤ 2*δ ∧ |a.v (l+1) - a.v l| ≤ ((l:ℝ)+1)*δ^2
  have hu : a.y ≤ 1 := by linarith [Real.pi_le_four]
  exact ⟨by nlinarith, hb.trans (by
    linarith [hq l, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hxy 2)
      (show 0 ≤ (l:ℝ)+1 by positivity)])⟩

/-- Discrete second differences are uniformly of second order. -/
theorem p_diff2 (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    |(p (l+2) δ - p (l+1) δ) - (p (l+1) δ - p l δ)| ≤ 3*δ^2 := by
  have e : ((l:ℝ)+2) * ((p (l+2) δ - p (l+1) δ) - (p (l+1) δ - p l δ)) =
      (2*(l:ℝ)+3) * ((Real.cos δ - 1) * p (l+1) δ) - (p (l+1) δ - p l δ) := by
    linear_combination p_recur l δ
  have hx : |Real.cos δ - 1| ≤ δ^2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one δ] : Real.cos δ - 1 ≤ 0)]
    linarith [cos_half_eq δ, Real.sin_sq_le_sq (x := δ / 2), sq_nonneg δ]
  have h : |(Real.cos δ - 1) * p (l+1) δ| ≤ δ^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (p_abs_le_one _ _ hδ hd)).trans hx
  have hm : 0 < (l:ℝ)+2 := by positivity
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm, ← abs_mul, e, abs_of_pos hm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(l:ℝ)+3)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(l:ℝ)+3 by positivity),
    (p_diff l δ hδ hd).2, sq_nonneg δ]

/-- Bounds on the whole open angular interval. For an obtuse angle flip
the sign of the odd degrees, so the recurrence has nonnegative cosine. -/
theorem p_oblique (β : ℝ) (h : 0 < β ∧ β < Real.pi) (l : ℕ) :
    |p l β| ≤ 1 ∧ (l:ℝ) * Real.sin β * p l β^2 ≤ 16 := by
  obtain ⟨e, he, hc⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 ≤ e * Real.cos β := by
    rcases le_total 0 (Real.cos β) with he | he
    · exact ⟨1, by norm_num, by simpa using he⟩
    · exact ⟨-1, by norm_num, by simpa using he⟩
  let a : WalkSeq := {
    x := e * Real.cos β
    y := Real.sin β
    hx := hc
    hy := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
    circle := by rw [mul_pow, he, one_mul, add_comm, Real.sin_sq_add_cos_sq]
    v := fun n => e^n * p n β
    zero := by simp
    one := by simp
    recur := by
      intro n
      rw [pow_add, he, pow_succ]
      linear_combination e^n * p_recur n β -
        ((2*n+3:ℝ) * Real.cos β * e^n * p (n+1) β) * he }
  have hv : a.v l^2 = p l β^2 := by
    change (e^l * p l β)^2 = _
    rw [mul_pow, pow_right_comm, he, one_pow, one_mul]
  have hs := a.v_sq_le l
  have hd := a.v_decay l
  rw [hv] at hs hd
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, hd⟩

end
end Pendulum.Spherical
