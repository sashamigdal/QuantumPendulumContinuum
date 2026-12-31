module

public import Spherical.LoopGridFK
public import Spherical.Limit

/-!
# The two-arc Feynman–Kac formula in the variables of Theorem 6.7(b)

The heat times are ξ²x and ξ²(1−x). The coefficient b²/16 of each
rotor gives h²/(64x²) on the first arc and h²/(64(1−x)²) on the second.
The exponential of the negative occupation integral is integrable on
any probability space carrying a process with continuous sample paths
and measurable sections.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ → Ω → Point) (hm : ∀ s, Measurable (Y s)) (hc : ∀ ω, Continuous (fun s => Y s ω))

include hm hc in
private theorem occupation_measurable (d : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Measurable fun ω => ∫ s in a..b, d*(1-height (Y s ω)^2) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hY := (measurable_uncurry_of_continuous_of_measurable (u := Y) hc hm).comp
    (measurable_swap (α := Ω) (β := ℝ))
  have hf : Measurable (Function.uncurry (fun ω s => d*(1-height (Y s ω)^2))) :=
    measurable_const.mul (measurable_const.sub
      ((height_continuous.measurable.comp hY).pow_const (2:ℕ)))
  exact (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc a b))).measurable

include hm hc in
theorem grid_fk_integrable {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    Integrable (fun ω => Real.exp (-(∫ s in (0:ℝ)..ξ^2*x, h^2/(64*x^2)*(1-height (Y s ω)^2))
      - (∫ s in ξ^2*x..ξ^2, h^2/(64*(1-x)^2)*(1-height (Y s ω)^2)))) μ := by
  have ht : 0 ≤ ξ^2*x := by positivity
  have hu : ξ^2*x ≤ ξ^2 := mul_le_of_le_one_right (sq_nonneg _) hy.le
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (.of_forall fun ω => ?_)
  · exact ((occupation_measurable Y hm hc _ ht).neg.sub
      (occupation_measurable Y hm hc _ hu)).exp
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    have h0 (s : ℝ) : 0 ≤ 1-height (Y s ω)^2 := by
      nlinarith [height_horizontal_sq (Y s ω), sq_nonneg ‖horizontal (Y s ω)‖]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (intervalIntegral.integral_nonneg ht
      (fun s _ => mul_nonneg (by positivity) (h0 s)))).trans
        (intervalIntegral.integral_nonneg hu (fun s _ => mul_nonneg (by positivity) (h0 s))))

include hm hc in
/-- The occupation formula for a process with the prescribed heat words.
The expectation uses the real exponential and the probability measure μ. -/
theorem grid_fk_paper {x ξ : ℝ}
    (hfd : ∀ L : List Step, L ≠ [] → (∀ p ∈ L, 0 < p.1) → finish 0 L = ξ^2 →
      (mass (ξ^2) : ℂ) * (∫ ω, obs 0 L (fun s => Y s ω) ∂μ) = diagonalTrace (opWord L))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    heatTrace calculus rotor x ξ h / heatTrace calculus rotor x ξ 0 =
      Complex.ofReal (∫ ω, Real.exp (-(∫ s in (0:ℝ)..ξ^2*x, h^2/(64*x^2)*(1-height (Y s ω)^2))
        - (∫ s in ξ^2*x..ξ^2, h^2/(64*(1-x)^2)*(1-height (Y s ω)^2))) ∂μ) := by
  have ht : 0 < ξ^2*x := by positivity
  have hy' : 0 < 1-x := by linarith
  have hu : 0 < ξ^2*(1-x) := mul_pos (by positivity) hy'
  have he : ξ^2*x + ξ^2*(1-x) = ξ^2 := by ring
  have hi := grid_fk (μ := μ) Y hm hc (h/(2*x)) (-h/(2*(1-x))) ht hu (by rw [he]; exact hfd)
  rw [he, show (h/(2*x))^2/16 = h^2/(64*x^2) by ring,
    show (-h/(2*(1-x)))^2/16 = h^2/(64*(1-x)^2) by field_simp; ring,
    integral_complex_ofReal] at hi
  have hf : heatTrace calculus rotor x ξ 0 = (mass (ξ^2) : ℂ) := (normalization hx hy hξ).1
  rw [hf, div_eq_iff (Complex.ofReal_ne_zero.mpr (mass_pos (sq_pos_of_pos hξ)).ne'),mul_comm]
  exact hi.symm

end Pendulum.Spherical.Loop
