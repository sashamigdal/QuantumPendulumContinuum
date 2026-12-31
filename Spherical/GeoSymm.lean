module

public import Spherical.GeoAverage

/-!
# Reversibility of the spherical step

In a Haar frame one can exchange the endpoints of a fixed step by
multiplying the frame on the right by a reflection. Fubini then gives
symmetry for the angular average.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame

def framePair (δ : ℝ) (f g : Point → ℂ) (k : Frame) (u : Circle) :=
  f (act k north) * g (act k (polar δ u))

theorem avgFun_balance (δ : ℝ) (f g : Point → ℂ)
    (hf : Measurable (fun x => f x * avgFun δ g x))
    (hg : Measurable (fun x => g x * avgFun δ f x))
    (hi : Integrable (Function.uncurry (framePair δ f g)) ((rotations Space).prod direction))
    (hj : Integrable (Function.uncurry (framePair δ g f)) ((rotations Space).prod direction)) :
    (∫ x, f x * avgFun δ g x ∂uniform) = ∫ x, avgFun δ f x * g x ∂uniform := by
  have swap (a b : Point → ℂ) (hm : Measurable (fun x => a x * avgFun δ b x))
      (ht : Integrable (Function.uncurry (framePair δ a b)) ((rotations Space).prod direction)) :
      (∫ x, a x * avgFun δ b x ∂uniform) =
        ∫ u, ∫ k, framePair δ a b k u ∂rotations Space ∂direction := by
    rw [uniform, integral_map (act_left north).aemeasurable hm.aestronglyMeasurable,
      ← integral_integral_swap ht]
    simp only [framePair, integral_const_mul, avgFun_frame]
  simp_rw [mul_comm (avgFun δ f _) (g _)]
  rw [swap f g hf hi, swap g f hg hj]
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_mul_right_eq_self (μ := rotations Space)
    (fun k => framePair δ f g k u) (swapFrame north (polar δ u))]
  apply integral_congr_ae
  filter_upwards with k
  rw [framePair, framePair, act_mul, act_mul, swapFrame_left, swapFrame_right, mul_comm]

private theorem continuous_framePair (δ : ℝ) (f g : C(Point, ℂ)) :
    Integrable (Function.uncurry (framePair δ f g)) ((rotations Space).prod direction) := by
  have hc : Continuous (Function.uncurry (framePair δ f g)) :=
    (f.continuous.comp ((act_left north).comp continuous_fst)).mul
      (g.continuous.comp (act_polar_continuous δ))
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem average_symmetric (δ : ℝ) (f g : C(Point, ℂ)) :
    (∫ x, f x * average δ g x ∂uniform) = ∫ x, average δ f x * g x ∂uniform :=
  avgFun_balance δ f g (f.continuous.mul (average δ g).continuous).measurable
    (g.continuous.mul (average δ f).continuous).measurable
    (continuous_framePair δ f g) (continuous_framePair δ g f)

@[simp] theorem average_one (δ : ℝ) : average δ 1 = 1 := by
  ext x
  simp [average_apply]

theorem average_stationary (δ : ℝ) (f : C(Point, ℂ)) :
    (∫ x, average δ f x ∂uniform) = ∫ x, f x ∂uniform := by
  simpa using average_symmetric δ 1 f

end Pendulum.Spherical
