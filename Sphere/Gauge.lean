module

public import Sphere.Weights
public import Continuum

/-!
# The half phases and the two-step block

The half phase U_b = exp(i b cos Θ/2) is the exponential of a bounded
skew-adjoint operator. It is a contraction with inverse U_{-b}, it depends
continuously on b, and it preserves each weighted space.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical Filter Topology
open scoped InnerProductSpace

/-- The generator i (b/2) cos Θ of the half phase. -/
def Xg (b : ℝ) : Op := (Complex.I * ((b / 2 : ℝ) : ℂ)) • Jop

/-- The half phase exp(i b cos Θ/2). -/
def U (b : ℝ) : Op := NormedSpace.exp (Xg b)

theorem Xg_neg (b : ℝ) : Xg (-b) = -Xg b := by
  unfold Xg
  rw [← neg_smul]
  congr 1
  push_cast
  ring

theorem Xg_add (b b' : ℝ) : Xg (b + b') = Xg b + Xg b' := by
  unfold Xg
  rw [← add_smul]
  congr 1
  push_cast
  ring

theorem Xg_zero : Xg 0 = 0 := by
  unfold Xg
  simp

theorem Xg_comm (b b' : ℝ) : Xg b * Xg b' = Xg b' * Xg b := by
  unfold Xg
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

theorem U_eq_ex (b : ℝ) : U b = ex (Xg b) 1 := (ex_one _).symm

theorem U_neg_eq_ex (b : ℝ) : U (-b) = ex (Xg b) (-1) := by
  rw [U_eq_ex, Xg_neg, ex_neg]

theorem U_zero : U 0 = 1 := by
  rw [U, Xg_zero, NormedSpace.exp_zero]

theorem U_mul_neg (b : ℝ) : U b * U (-b) = 1 := by
  rw [U_eq_ex, U_neg_eq_ex, ex_mul_neg]

theorem U_neg_mul (b : ℝ) : U (-b) * U b = 1 := by
  rw [U_neg_eq_ex, U_eq_ex, ex_neg_mul]

theorem re_inner_Xg (b : ℝ) (u : Modes) : (⟪u, Xg b u⟫_ℂ).re = 0 := by
  have h := inner_Jop_im u
  change (⟪u, (Complex.I * ((b / 2 : ℝ) : ℂ)) • Jop u⟫_ℂ).re = 0
  rw [inner_smul_right]
  simp [Complex.mul_re, h]

theorem ex_Xg_norm (b s : ℝ) : ‖ex (Xg b) s‖ ≤ 1 := by
  rcases le_total 0 s with h | h
  · have := ex_norm_le_of_re (X := Xg b) (c := 0)
      (fun u => by rw [re_inner_Xg]; simp) h
    simpa using this
  · have h2 := ex_norm_le_of_re (X := Xg (-b)) (c := 0)
      (fun u => by rw [re_inner_Xg]; simp) (neg_nonneg.mpr h)
    rw [Xg_neg, ex_neg, neg_neg] at h2
    simpa using h2

theorem U_norm (b : ℝ) : ‖U b‖ ≤ 1 := by
  rw [U_eq_ex]
  exact ex_Xg_norm b 1

theorem Xg_norm (b : ℝ) : ‖Xg b‖ ≤ |b| := by
  unfold Xg
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (zero_lt_two' ℝ)]
  nlinarith [Jop_norm, abs_nonneg b, norm_nonneg Jop]

theorem continuous_Xg : Continuous Xg := by
  unfold Xg
  fun_prop

theorem continuous_U : Continuous U := by
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ Op
  exact NormedSpace.exp_continuous.comp continuous_Xg

theorem maps_Xg (k : ℕ) (b : ℝ) : Maps k k (Xg b) (|b| / 2 * (2 ^ k + 1)) := by
  have h := (maps_Jop k).smul (Complex.I * ((b / 2 : ℝ) : ℂ))
  have e : ‖Complex.I * ((b / 2 : ℝ) : ℂ)‖ = |b| / 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (zero_lt_two' ℝ)]
  rwa [e] at h

theorem maps_U (k : ℕ) (b : ℝ) : Maps k k (U b) (Real.exp (|b| / 2 * (2 ^ k + 1))) := by
  have h := maps_ex (maps_Xg k b) 1
  rwa [abs_one, mul_one, ← U_eq_ex] at h

/-- The two-step block of the walk in the gauge of the field b. -/
def pairOp (b δ : ℝ) : Op := (U b * step δ * U (-b)) * (U (-b) * step δ * U b)

theorem pairOp_norm (b δ : ℝ) : ‖pairOp b δ‖ ≤ 1 :=
  norm_mul_le_one (norm_mul_le_one (norm_mul_le_one (U_norm _) (step_norm δ)) (U_norm _))
    (norm_mul_le_one (norm_mul_le_one (U_norm _) (step_norm δ)) (U_norm _))

theorem pairOp_zero (δ : ℝ) : pairOp 0 δ = step δ ^ 2 := by
  simp [pairOp, U_zero, sq]

/-- The gauge of the first arc: the half phase outside and its inverse inside. -/
def gaugeL (b : ℕ → ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀)) : Gauge Modes where
  U n := U (b n)
  V n := U (-(b n))
  outer := Eventually.of_forall fun _ => U_norm _
  inner := Eventually.of_forall fun _ => U_norm _
  inverse := Eventually.of_forall fun n x => by
    change (U (b n) * U (-(b n))) x = x
    rw [U_mul_neg]
    rfl
  limit x := ⟨U (-b₀) x, by
    have h := (continuous_U.tendsto (-b₀)).comp hb.neg
    exact ((ContinuousLinearMap.apply ℂ Modes x).continuous.tendsto _).comp h⟩

/-- The gauge of the second arc, with the two factors exchanged. -/
def gaugeR (b : ℕ → ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀)) : Gauge Modes where
  U n := U (-(b n))
  V n := U (b n)
  outer := Eventually.of_forall fun _ => U_norm _
  inner := Eventually.of_forall fun _ => U_norm _
  inverse := Eventually.of_forall fun n x => by
    change (U (-(b n)) * U (b n)) x = x
    rw [U_neg_mul]
    rfl
  limit x := ⟨U b₀ x, by
    have h := (continuous_U.tendsto b₀).comp hb
    exact ((ContinuousLinearMap.apply ℂ Modes x).continuous.tendsto _).comp h⟩

theorem gaugedPair_L (δ b : ℕ → ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀)) (n : ℕ) :
    gaugedPair (fun n => step (δ n)) (gaugeL b b₀ hb).U (gaugeL b b₀ hb).V n =
      pairOp (b n) (δ n) := rfl

theorem gaugedPair_R (δ b : ℕ → ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀)) (n : ℕ) :
    gaugedPair (fun n => step (δ n)) (gaugeR b b₀ hb).V (gaugeR b b₀ hb).U n =
      pairOp (b n) (δ n) := rfl

end Pendulum.Sphere
