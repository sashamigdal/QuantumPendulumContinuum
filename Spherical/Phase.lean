module

public import Spherical.Latitude
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact second variation of the two-step walk in the source

The phase is the operator exponential of multiplication by i b cos θ / 2.
We differentiate in a real parameter s from zero to one. The first variation
at zero is a mixed commutator. The second variation is a sum of conjugated
double commutators and products of first commutators.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open NormedSpace ContinuousLinearMap

local instance : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op

def scale (b : ℝ) : ℂ := (b:ℂ) / 2 * Complex.I
def generator (b : ℝ) : Op := scale b • latitude
def phase (b : ℝ) : Op := exp (generator b)

theorem gen_skew (b : ℝ) : generator b ∈ skewAdjoint Op := by
  refine IsSelfAdjoint.smul_mem_skewAdjoint ?_ ?_
  · simp [skewAdjoint.mem_iff, scale]
  · exact latitude_adjoint

theorem unit_exp {Y : Op} (hy : Y ∈ skewAdjoint Op) (s : ℝ) :
    ‖exp (s • Y)‖ = 1 := by
  have h : s • Y ∈ skewAdjoint Op := by
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp hy, smul_neg]
  exact CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint h)

theorem phase_norm (b : ℝ) : ‖phase b‖ = 1 := by simpa [phase] using unit_exp (gen_skew b) 1

theorem exp_cancel (Y : Op) (s : ℝ) : exp (s • Y) * exp (s • -Y) = 1 := by
  rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

theorem phase_neg (b : ℝ) : generator (-b) = -generator b := by
  simp [generator, scale, neg_div]

theorem phase_cancel (b : ℝ) : phase b * phase (-b) = 1 := by
  rw [phase, phase, phase_neg]
  simpa using exp_cancel (generator b) 1

theorem phase_continuous : Continuous phase := by
  unfold phase generator scale
  apply exp_continuous.comp
  fun_prop

def rotate (Y A : Op) (s : ℝ) : Op := exp (s • Y) * A * exp (s • -Y)
def bracket (Y A : Op) : Op := Y*A - A*Y

@[simp] theorem rotate_zero (Y A : Op) : rotate Y A 0 = A := by simp [rotate]

theorem rotate_fixed {Y A : Op} (h : Commute Y A) (s : ℝ) : rotate Y A s = A := by
  rw [rotate, (h.smul_left s).exp_left.eq, mul_assoc, exp_cancel, mul_one]

theorem rotate_norm {Y : Op} (hy : Y ∈ skewAdjoint Op) (A : Op) (s : ℝ) :
    ‖rotate Y A s‖ ≤ ‖A‖ := by
  unfold rotate
  refine (norm_mul_le _ _).trans ?_
  rw [unit_exp ((skewAdjoint Op).neg_mem hy) s, mul_one]
  exact (norm_mul_le _ _).trans (by rw [unit_exp hy, one_mul])

theorem rotate_deriv (Y A : Op) (s : ℝ) :
    HasDerivAt (rotate Y A) (rotate Y (bracket Y A) s) s := by
  have h := ((hasDerivAt_exp_smul_const Y s).mul_const A).fun_mul
    (hasDerivAt_exp_smul_const' (-Y) s)
  convert h using 1
  · rfl
  simp only [rotate, bracket, mul_add, add_mul, neg_mul, mul_neg, sub_eq_add_neg, mul_assoc]

theorem rotate_cont (Y A : Op) : Continuous (rotate Y A) :=
  continuous_iff_continuousAt.mpr fun s => (rotate_deriv Y A s).continuousAt

def path (Y A : Op) (s : ℝ) := rotate Y A s * rotate (-Y) A s

def variation (Y A : Op) (s : ℝ) :=
  rotate Y (bracket Y A) s * rotate (-Y) A s +
    rotate Y A s * rotate (-Y) (bracket (-Y) A) s

def curvature (Y A : Op) (s : ℝ) :=
  rotate Y (bracket Y (bracket Y A)) s * rotate (-Y) A s +
    rotate Y (bracket Y A) s * rotate (-Y) (bracket (-Y) A) s +
  (rotate Y (bracket Y A) s * rotate (-Y) (bracket (-Y) A) s +
    rotate Y A s * rotate (-Y) (bracket (-Y) (bracket (-Y) A)) s)

theorem path_deriv (Y A : Op) (s : ℝ) :
    HasDerivAt (path Y A) (variation Y A s) s :=
  (rotate_deriv Y A s).fun_mul (rotate_deriv (-Y) A s)

theorem variation_deriv (Y A : Op) (s : ℝ) :
    HasDerivAt (variation Y A) (curvature Y A s) s :=
  ((rotate_deriv Y (bracket Y A) s).fun_mul (rotate_deriv (-Y) A s)).add
    ((rotate_deriv Y A s).fun_mul (rotate_deriv (-Y) (bracket (-Y) A) s))

theorem curvature_cont (Y A : Op) : Continuous (curvature Y A) := by
  unfold curvature
  repeat' first | exact rotate_cont _ _ | apply Continuous.add | apply Continuous.mul

theorem neg_bracket (Y A : Op) : bracket (-Y) A = -bracket Y A := by
  simp [bracket, sub_eq_add_neg, add_comm]

theorem neg_double (Y A : Op) :
    bracket (-Y) (bracket (-Y) A) = bracket Y (bracket Y A) := by
  rw [neg_bracket, neg_bracket, bracket, mul_neg, neg_mul, neg_sub_neg, neg_sub, bracket]
  rfl

theorem variation_zero (Y A : Op) : variation Y A 0 = bracket (bracket Y A) A := by
  rw [variation, rotate_zero, rotate_zero, rotate_zero, rotate_zero, neg_bracket, mul_neg]
  rfl

theorem curvature_bound {Y A : Op} (hy : Y ∈ skewAdjoint Op) (ha : ‖A‖ ≤ 1) (s : ℝ) :
    ‖curvature Y A s‖ ≤ 2 * (‖bracket Y (bracket Y A)‖ + ‖bracket Y A‖^2) := by
  have hn := (skewAdjoint Op).neg_mem hy
  have h (B C : Op) : ‖rotate Y B s * rotate (-Y) C s‖ ≤ ‖B‖ * ‖C‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (rotate_norm hy _ _) (rotate_norm hn _ _)
      (norm_nonneg _) (norm_nonneg _))
  unfold curvature
  rw [neg_double, neg_bracket]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (h _ _) (h _ _))) ((norm_add_le _ _).trans (add_le_add (h _ _) (h _ _)))).trans ?_)
  rw [norm_neg]
  linarith [mul_le_of_le_one_left (norm_nonneg (bracket Y (bracket Y A))) ha,
    mul_le_of_le_one_right (norm_nonneg (bracket Y (bracket Y A))) ha]

theorem path_taylor (Y A : Op) :
    path Y A 1 - A^2 = bracket (bracket Y A) A +
      ∫ s : ℝ in 0..1, (1-s) • curvature Y A s := by
  let F (s : ℝ) := path Y A s + (1-s) • variation Y A s
  have hf (s : ℝ) : HasDerivAt F ((1-s) • curvature Y A s) s := by
    have h := (path_deriv Y A s).add
      (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).smul (variation_deriv Y A s))
    convert h using 1
    simp [sub_eq_add_neg, add_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (((continuous_const.sub continuous_id).smul (curvature_cont Y A)).intervalIntegrable 0 1)]
  simp only [F, sub_self, zero_smul, add_zero, sub_zero, one_smul, variation_zero]
  have hh : path Y A 0 = A^2 := by simp [path, sq]
  rw [hh]; abel

end Pendulum.Spherical
