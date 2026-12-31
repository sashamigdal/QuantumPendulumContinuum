module

public import Spherical.MirrorAngles
public import Spherical.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The circle mean of a null linear form

When A²+B²+C² vanishes, averaging the lth power of the linear form at
polar angle δ gives Pₗ(cos δ) Aˡ. Integration by parts around the tangent
circle gives the Legendre recurrence, including the case A = 0.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped Real

private theorem circle_partial_zero (f g : Circle → ℂ) (hg : Continuous g)
    (h : ∀ u : Circle, ∀ t : ℝ,
      HasDerivAt (fun s => f (Circle.exp s * u)) (g (Circle.exp t * u)) t) :
    (∫ u, g u ∂direction) = 0 := by
  have hp : (0:ℝ) < 2*π := by positivity
  have h2 : Circle.exp (2*π) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hu (u : Circle) : (∫ t in Set.Ioc (0:ℝ) (2*π), g (Circle.exp t * u)) = 0 := by
    rw [← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h u t) ((hg.comp (Circle.exp.continuous.mul continuous_const)).intervalIntegrable _ _)]
    rw [h2, Circle.exp_zero, sub_self]
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable (Function.uncurry (fun t u => g (Circle.exp t * u)))
      ((volume.restrict (Set.Ioc (0:ℝ) (2*π))).prod direction) := by
    have hc : Continuous (Function.uncurry (fun t u => g (Circle.exp t * u))) :=
      hg.comp ((Circle.exp.continuous.comp continuous_fst).mul continuous_snd)
    exact (integrable_const M).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun i => hM _ (Set.mem_univ _))
  have hi := integral_integral_swap hint
  simp_rw [hu, integral_zero, integral_mul_left_eq_self g] at hi
  rw [← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_const, sub_zero] at hi
  exact (smul_eq_zero.mp hi).resolve_left hp.ne'

private def orbit (δ : ℝ) (A B C : ℂ) (u : Circle) : ℂ :=
  Real.cos δ * A + Real.sin δ * (B * (u : ℂ).re + C * (u : ℂ).im)
private def speed (δ : ℝ) (B C : ℂ) (u : Circle) : ℂ :=
  Real.sin δ * (C * (u : ℂ).re - B * (u : ℂ).im)

private theorem angular_re (u : Circle) (t : ℝ) :
    HasDerivAt (fun s => ((Circle.exp s * u : Circle) : ℂ).re)
      (-((Circle.exp t * u : Circle) : ℂ).im) t := by
  simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  convert ((Real.hasDerivAt_cos t).mul_const (u:ℂ).re).fun_sub
    ((Real.hasDerivAt_sin t).mul_const (u:ℂ).im) using 1
  ring

private theorem angular_im (u : Circle) (t : ℝ) :
    HasDerivAt (fun s => ((Circle.exp s * u : Circle) : ℂ).im)
      (((Circle.exp t * u : Circle) : ℂ).re) t := by
  simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  convert ((Real.hasDerivAt_cos t).mul_const (u:ℂ).im).fun_add
    ((Real.hasDerivAt_sin t).mul_const (u:ℂ).re) using 1
  ring

private theorem orbit_deriv (δ : ℝ) (A B C : ℂ) (u : Circle) (t : ℝ) :
    HasDerivAt (fun s => orbit δ A B C (Circle.exp s * u))
      (speed δ B C (Circle.exp t * u)) t := by
  have h := (((angular_re u t).ofReal_comp.const_mul B).fun_add
    ((angular_im u t).ofReal_comp.const_mul C)).const_mul (Real.sin δ : ℂ)
  convert h.const_add ((Real.cos δ : ℂ) * A) using 1
  · rfl
  unfold speed
  push_cast
  ring

private theorem speed_deriv (δ : ℝ) (A B C : ℂ) (u : Circle) (t : ℝ) :
    HasDerivAt (fun s => speed δ B C (Circle.exp s * u))
      ((Real.cos δ : ℂ) * A - orbit δ A B C (Circle.exp t * u)) t := by
  have h := (((angular_re u t).ofReal_comp.const_mul C).fun_sub
    ((angular_im u t).ofReal_comp.const_mul B)).const_mul (Real.sin δ : ℂ)
  convert h using 1
  · rfl
  unfold orbit
  push_cast
  ring

private theorem speed_sq (δ : ℝ) (A B C : ℂ) (hn : A^2 + B^2 + C^2 = 0) (u : Circle) :
    speed δ B C u ^ 2 =
      2 * (Real.cos δ : ℂ) * A * orbit δ A B C u - A^2 - orbit δ A B C u ^ 2 := by
  have hv : ((u : ℂ).re:ℂ)^2 + ((u : ℂ).im:ℂ)^2 = 1 := by
    exact_mod_cast (show (u:ℂ).re^2 + (u:ℂ).im^2 = 1 by
      simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe u)
  have hd : (Real.sin δ:ℂ)^2 + (Real.cos δ:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq δ
  unfold speed orbit
  linear_combination
    (Real.sin δ : ℂ)^2 * (B^2+C^2) * hv + (Real.sin δ : ℂ)^2 * hn - A^2 * hd


private theorem continuous_orbit (δ : ℝ) (A B C : ℂ) : Continuous (orbit δ A B C) := by
  unfold orbit
  fun_prop

private theorem orbit_recur (δ : ℝ) (A B C : ℂ) (hn : A^2 + B^2 + C^2 = 0) (l : ℕ) :
    (l+2:ℂ) * (∫ u, orbit δ A B C u ^ (l+2) ∂direction) =
      (2*l+3 : ℂ) * Real.cos δ * A * (∫ u, orbit δ A B C u ^ (l+1) ∂direction) -
      (l+1:ℂ)*A^2 * (∫ u, orbit δ A B C u ^ l ∂direction) := by
  let F := orbit δ A B C
  let G := speed δ B C
  let a := (2*l+3 : ℂ) * Real.cos δ * A
  let b := (l+1:ℂ)*A^2
  let c := (l+2:ℂ)
  have hc : Continuous F := continuous_orbit δ A B C
  have hi (k : ℕ) (z : ℂ) : Integrable (fun u => z * F u ^ k) direction :=
    ((hc.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have h := circle_partial_zero (fun u => G u * F u ^ (l+1))
    (fun u => a * F u ^ (l+1) - b * F u ^ l - c * F u ^ (l+2)) (by fun_prop) (by
      intro u t
      have h' := (speed_deriv δ A B C u t).fun_mul ((orbit_deriv δ A B C u t).pow (l+1))
      change HasDerivAt _ (((Real.cos δ : ℂ) * A - F (Circle.exp t * u)) *
          F (Circle.exp t * u) ^ (l+1) + G (Circle.exp t * u) *
          (↑(l+1 : ℕ) * F (Circle.exp t * u) ^ (l+1-1) * G (Circle.exp t * u))) t at h'
      convert h' using 1
      have hg : G (Circle.exp t * u) ^ 2 = 2 * (Real.cos δ : ℂ) * A * F (Circle.exp t * u) -
        A^2 - F (Circle.exp t * u)^2 := speed_sq δ A B C hn _
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, a, b, c, pow_add, pow_one]
      linear_combination - (l+1:ℂ) * F (Circle.exp t * u) ^ l * hg)
  have hib : Integrable (fun u => a * F u ^ (l+1) - b * F u ^ l) direction :=
    (hi _ a).sub (hi _ b)
  rw [integral_sub hib (hi (l+2) c), integral_sub (hi (l+1) a) (hi l b),
    integral_const_mul, integral_const_mul, integral_const_mul, sub_eq_zero] at h
  exact h.symm

/-- Circle mean of the lth power of any complex null linear form.
The three coefficients are its values on an orthonormal real frame. -/
theorem circle_null_mean (δ : ℝ) (A B C : ℂ) (hn : A^2 + B^2 + C^2 = 0) (l : ℕ) :
    (∫ u : Circle, ((Real.cos δ : ℂ) * A + Real.sin δ *
      (B * (u:ℂ).re + C * (u:ℂ).im)) ^ l ∂direction) = (p l δ : ℂ) * A^l := by
  change (∫ u, orbit δ A B C u ^ l ∂direction) = _
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hc := continuous_orbit δ A B C
    have h := circle_partial_zero (speed δ B C)
      (fun u => (Real.cos δ : ℂ)*A - orbit δ A B C u) (continuous_const.sub hc)
      (speed_deriv δ A B C)
    rw [integral_sub (integrable_const _) (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const, probReal_univ, one_smul, sub_eq_zero] at h
    simp [h.symm]
  | more l ih ih' =>
    apply mul_left_cancel₀ (show (l+2:ℂ) ≠ 0 by exact_mod_cast (by positivity : l+2 ≠ 0))
    rw [orbit_recur δ A B C hn l, ih, ih']
    have h := congrArg Complex.ofReal (p_recur l δ)
    push_cast at h
    rw [← mul_assoc ((l:ℂ)+2), h, Complex.ofReal_cos]
    ring

end Pendulum.Spherical
