module

public import Spherical.SourceSlope
public import Spherical.MeanLimit

/-!
# The mean response from pointwise convergence of real sources

This applies also when the source direction differs from the phase
axis. A bound on the test functions and the proved second moment
suffice. Neither analyticity of a limiting family nor convergence
through nonreal sources is needed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

theorem source_derivative_limit {N : ℕ → ℕ} {β : ℕ → ℝ} {ξ : ℝ}
    (e : Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
    (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop) (hξ : 0 < ξ)
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (F : ∀ n, C(Polygon (N n),ℂ)) {C : ℝ} (hC : ∀ᶠ n in atTop, ‖F n‖ ≤ C)
    {G : ℝ → ℂ} (hG : ∀ z : ℝ,
      Tendsto (fun n => sourceIntegral (β n) (hb n) (N n) (h6 n) (F n) e (z:ℂ)) atTop (𝓝 (G z))) :
    DifferentiableAt ℝ G 0 ∧ Tendsto (fun n => (N n:ℂ) * ∫ X,
      (axisMean (N n) (β n) e X : ℂ) * F n X ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (((1/2:ℝ):ℂ) / Complex.I * deriv G 0)) := by
  have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hd : Tendsto (fun n => Real.pi-β n) atTop (𝓝 0) := by
    refine (hs.div_atTop (Real.tendsto_sqrt_atTop.comp hN')).congr' ?_
    filter_upwards [hs.eventually_const_lt hξ] with n hn
    exact mul_div_cancel_left₀ _ (left_ne_zero_of_mul hn.ne')
  have ht : Tendsto (fun n => N n * (Real.pi-β n)^2) atTop (𝓝 (ξ^2)) := by
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)] using hs.pow 2
  let a := ξ^2/2
  let t := ξ^2+1
  obtain ⟨M,hM,hm⟩ := directionSum_sq_bound (show 0 < a by unfold a; positivity)
    (show 0 < t by unfold t; positivity)
  let f := fun n => sourceIntegral (β n) (hb n) (N n) (h6 n) (F n) e
  have h : ∀ᶠ n in atTop, ∀ z : ℝ, ‖f n z - f n 0 - (z:ℂ) * deriv (f n) 0‖ ≤ (3*C*M)*z^2 := by
    filter_upwards [hC,hN.eventually (eventually_ge_atTop 32),
      hd.eventually_le_const (by positivity : 0 < Real.pi/4),
      ht.eventually_const_le (show a < ξ^2 by unfold a; nlinarith),
      ht.eventually_le_const (show ξ^2 < t by unfold t; linarith)] with n hc hn hu hl hr
    intro z
    have hm' := hm (h6 n) (source_angle (hb n)) hn (he n) hu hl hr e
    simp only [sub_sub_cancel] at hm'
    refine (source_remainder (hb n) (h6 n) (F n) e z).trans ?_
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 3*z^2*‖F n‖)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*z^2*M by positivity)]
  obtain ⟨hg,hl⟩ := slope_of_remainder (d := fun n => deriv (f n) 0) hG (by simpa using h)
  refine ⟨hg,(((physical_radius_limit hd).ofReal.div_const Complex.I).mul hl).congr' ?_⟩
  filter_upwards with n
  rw [axisMean_source, ← mul_assoc]
  unfold f
  congr 1
  have hh : (N n:ℂ) ≠ 0 := by exact_mod_cast (show N n ≠ 0 from by have := h6 n; omega)
  field_simp

end Pendulum.Spherical
