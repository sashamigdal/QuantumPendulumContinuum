module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cancellation on a reflected pair of paths (§S38.8)

The reflection of the middle vertex is explicit. The pointwise estimate is
valid in any real inner product space, including for a returning path.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

open scoped RealInnerProductSpace
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x y z e : E} {δ : ℝ}

/-- A pair of spherical steps of angle δ from x via y to z. -/
structure TwoStep (δ : ℝ) (x y z : E) : Prop where
  first : ‖x‖ = 1
  middle : ‖y‖ = 1
  last : ‖z‖ = 1
  left : ⟪x, y⟫ = cos δ
  right : ⟪y, z⟫ = cos δ

/-- The reflected intermediate vertex. For x = z the formula reflects
through the line of x and exchanges opposite choices of tangent. -/
def reflectMid (δ : ℝ) (x y z : E) : E :=
  (2 * cos δ / (1 + ⟪x, z⟫)) • (x + z) - y

/-- The complex phase factor in (S38.21), before averaging the paths. -/
def pathPhase (b : ℝ) (e x y z : E) : ℂ :=
  Complex.exp ((b / 2 * (⟪e, x + z⟫ - 2 * ⟪e, y⟫) : ℝ) * Complex.I)

theorem TwoStep.ends (h : TwoStep δ x y z) :
    2 * cos δ ^ 2 - 1 ≤ ⟪x, z⟫ ∧ ⟪x, z⟫ ≤ 1 := by
  have he := abs_real_inner_le_norm y (x + z)
  rw [h.middle, one_mul, inner_add_right, real_inner_comm x y, h.left, h.right] at he
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr he
  rw [sq_abs, norm_add_sq_real, h.first, h.last] at hs
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm x z)
  rw [h.first, h.last, mul_one] at hu
  exact ⟨by linarith, hu⟩

theorem TwoStep.ends_nonneg (h : TwoStep δ x y z) (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    0 ≤ ⟪x, z⟫ := by
  have ht := cos_le_cos_of_nonneg_of_le_pi hd (by linarith [pi_pos]) hp
  rw [cos_pi_div_four] at ht
  have hc : 0 ≤ √2 / 2 := by positivity
  have hs := (sq_le_sq₀ hc (hc.trans ht)).mpr ht
  linarith [h.ends.1, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem TwoStep.reflect (h : TwoStep δ x y z) (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    TwoStep δ x (reflectMid δ x y z) z := by
  have hpos : 0 < 1 + ⟪x, z⟫ := by linarith [h.ends_nonneg hd hp]
  refine ⟨h.first, ?_, h.last, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [reflectMid, norm_sub_sq_real, real_inner_smul_left, inner_add_left, h.left,
      real_inner_comm y z, h.right, h.middle, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_add_sq_real, h.first, h.last]
    field_simp
    ring
  · rw [reflectMid, inner_sub_right, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, h.first, h.left]
    field_simp
    ring
  · rw [reflectMid, inner_sub_left, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, h.last, h.right]
    field_simp
    ring

private theorem dist_first (h : TwoStep δ x y z) (hd : 0 ≤ δ) : ‖x - y‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hd).mp
  rw [norm_sub_sq_real, h.left, h.first, h.middle]
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

theorem TwoStep.reflect_dist (h : TwoStep δ x y z) (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    ‖y - reflectMid δ x y z‖ ≤ 2 * δ := by
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub y x _).trans
    (add_le_add (by rw [norm_sub_rev]; exact dist_first h hd) (dist_first (h.reflect hd hp) hd))

theorem TwoStep.reflect_center (h : TwoStep δ x y z) (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    |1 - 2 * cos δ / (1 + ⟪x, z⟫)| ≤ δ ^ 2 := by
  have hn := h.ends_nonneg hd hp
  have hpos : 0 < 1 + ⟪x, z⟫ := by linarith
  have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
  rw [show 1 - 2 * cos δ / (1 + ⟪x, z⟫) =
    (1 + ⟪x, z⟫ - 2 * cos δ) / (1 + ⟪x, z⟫) by rw [sub_div, div_self hpos.ne'],
    abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hlo := h.ends.1
  have hhi := h.ends.2
  have h2 := mul_nonneg (sq_nonneg δ) hn
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (cos δ - 1)], by linarith⟩

private theorem exp_cos_bound (a c : ℝ) :
    ‖(Complex.exp ((a + c : ℝ) * Complex.I) + Complex.exp ((a - c : ℝ) * Complex.I)) / 2
      - 1‖ ≤ |a| + c ^ 2 / 2 := by
  have hf :
      (Complex.exp ((a + c : ℝ) * Complex.I) + Complex.exp ((a - c : ℝ) * Complex.I)) / 2 =
        Complex.exp (a * Complex.I) * (cos c : ℂ) := by
    rw [Complex.ofReal_cos, div_eq_iff (by norm_num : (2:ℂ) ≠ 0), mul_assoc, mul_comm _ (2:ℂ),
      Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_add,
      Complex.ofReal_sub]
    ring_nf
  rw [hf]
  have hc : ‖(cos c : ℂ) - 1‖ ≤ c^2 / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := c)]
  have ha : ‖Complex.exp (a * Complex.I) - 1‖ ≤ |a| := by
    rw [mul_comm, ← Real.norm_eq_abs]
    exact norm_exp_I_mul_ofReal_sub_one_le
  rw [show Complex.exp (a * Complex.I) * (cos c : ℂ) - 1 =
      (Complex.exp (a * Complex.I) - 1) + Complex.exp (a * Complex.I) * ((cos c : ℂ) - 1)
        by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact add_le_add ha hc

/-- The exact coefficient in the two-step comparison of §S38.8(a). -/
def comparisonCoeff (b δ : ℝ) : ℝ := (|b| + b^2 / 2) * δ^2

theorem comparisonCoeff_nonneg (b δ : ℝ) : 0 ≤ comparisonCoeff b δ := by
  unfold comparisonCoeff
  positivity

/-- Averaging the two phases cancels the term linear in the angular step.
No assumption on b, the tangent law, or the ambient dimension is needed. -/
theorem TwoStep.phase_bound (h : TwoStep δ x y z) (hd : 0 ≤ δ) (hp : δ ≤ π / 4)
    (he : ‖e‖ = 1) (b : ℝ) :
    ‖(pathPhase b e x y z + pathPhase b e x (reflectMid δ x y z) z) / 2 - 1‖ ≤
      comparisonCoeff b δ := by
  let u := reflectMid δ x y z
  let a := b / 2 * (⟪e, x + z⟫ - ⟪e, y⟫ - ⟪e, u⟫)
  let c := b / 2 * (⟪e, u⟫ - ⟪e, y⟫)
  have ha : |a| ≤ |b| * δ^2 := by
    have ht : |⟪e, x + z⟫| ≤ 2 := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [he, one_mul]
      exact (norm_add_le _ _).trans (by rw [h.first, h.last]; norm_num)
    have hi : a = b / 2 * ((1 - 2 * cos δ / (1 + ⟪x, z⟫)) * ⟪e, x + z⟫) := by
      unfold a u reflectMid
      rw [inner_sub_right, real_inner_smul_right]
      ring
    rw [hi, abs_mul, abs_div, Nat.abs_ofNat, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (h.reflect_center hd hp) ht (abs_nonneg _)
      (sq_nonneg _)) (by positivity : 0 ≤ |b|/2)).trans_eq (by ring)
  have hc : |c| ≤ |b| * δ := by
    have ht : |⟪e, u - y⟫| ≤ 2 * δ := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [he, one_mul, norm_sub_rev]
      exact h.reflect_dist hd hp
    unfold c
    rw [← inner_sub_right, abs_mul, abs_div, Nat.abs_ofNat]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |b|/2)).trans_eq (by ring)
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |b| * δ)).mpr hc
  rw [sq_abs, mul_pow |b| δ, sq_abs] at hs
  have hb := exp_cos_bound a c
  rw [show a + c = b / 2 * (⟪e, x + z⟫ - 2 * ⟪e, y⟫) by unfold a c; ring,
    show a - c = b / 2 * (⟪e, x + z⟫ - 2 * ⟪e, u⟫) by unfold a c; ring] at hb
  apply hb.trans
  unfold comparisonCoeff
  linarith

end Pendulum.Spherical
