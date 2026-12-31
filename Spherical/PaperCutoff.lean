module

public import Spherical.ScaledAngles

/-!
# Theorem 6.7(c) with the finite interval in the paper

Restrict the law of u to (0, Nπ²/36] and average the midpoint ratio
with respect to the renormalized law. The retained mass tends to one.
The law may have atoms, including at a finite cutoff.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

private def paperRange (n : ℕ) : Set ℝ := Ioc 0 ((n:ℝ)*Real.pi^2/36)

/-- The whole truncated interval lies in the physical angle range. -/
private theorem range_pos {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ paperRange n) :
    scaledAngle n u ∈ Ioo 0 Real.pi := by
  have h₀ := hu.1
  have h : u < (Real.pi * Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have ha : 0 < (n:ℝ)*Real.pi^2 := by positivity
    linarith [hu.2]
  have hb : Real.sqrt u < Real.pi * Real.sqrt n := by
    nlinarith [Real.sq_sqrt h₀.le, Real.sqrt_nonneg u,
      show 0 < Real.pi * Real.sqrt n by positivity]
  exact ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr hb),
    sub_lt_self _ (by positivity)⟩

/-- Extend by zero outside the moving interval. The unit bound gives
dominated convergence for both the midpoint ratio and the constant one. -/
private theorem integral_cut (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ᶠ n in atTop, Measurable (fun b : Ioo (0:ℝ) Real.pi => F n b) ∧
      ∀ b ∈ Ioo 0 Real.pi, ‖F n b‖ ≤ 1)
    (hf : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (scaledAngle (N n) u)) atTop (𝓝 (f u))) :
    Tendsto (fun n => ∫ u in paperRange (N n), F n (scaledAngle (N n) u) ∂μ)
      atTop (𝓝 (∫ u, f u ∂μ)) := by
  have hR : Tendsto (fun n => (N n:ℝ)*Real.pi^2/36) atTop atTop :=
    ((tendsto_natCast_atTop_iff.mpr hN :
      Tendsto (fun n => (N n:ℝ)) atTop atTop).atTop_mul_const
        (by positivity : 0 < Real.pi^2)).atTop_div_const (by norm_num)
  have me (n : ℕ) : MeasurableSet (paperRange (N n)) := measurableSet_Ioc
  have h : Tendsto (fun n => ∫ u, (paperRange (N n)).indicator (angleCut (N n) (F n)) u ∂μ)
      atTop (𝓝 (∫ u, f u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (hF.mono fun n hn => ((angleCut_measurable _ hn.1).indicator (me n)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hF,hN.eventually (eventually_gt_atTop 0)] with n hn hn'
      apply Eventually.of_forall
      intro u
      by_cases hb : u ∈ paperRange (N n)
      · rw [Set.indicator_of_mem hb,angleCut,ite_eq_left (range_pos hn' hb)]
        exact hn.2 _ (range_pos hn' hb)
      · simp [hb]
    · filter_upwards [hu] with u hp
      refine (hf u hp).congr' ?_
      filter_upwards [hR.eventually (eventually_ge_atTop u),scaledAngle_mem hN hp] with n hn ha
      rw [Set.indicator_of_mem (show u ∈ paperRange (N n) from ⟨hp,hn⟩),angleCut,ite_eq_left ha]
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  rw [integral_indicator (me n)]
  exact setIntegral_congr_fun (me n) fun u hb => by rw [angleCut,ite_eq_left (range_pos hn hb)]

/-- Theorem 6.7(c) with the paper’s cutoff 0 < u ≤ Nπ²/36. The denominator
is the retained probability mass. It tends to one, so the ratio is
well-defined for all sufficiently large indices. -/
theorem midpoint_angle_average_paper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N m : ℕ → ℕ} {h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n =>
      (∫ u in Ioc (0:ℝ) ((N n:ℝ)*Real.pi^2/36),
        midpointWalk (N n) (m n) (scaledAngle (N n) u) (h n) /
        midpointWalk (N n) (m n) (scaledAngle (N n) u) 0 ∂μ) /
      (∫ _ in Ioc (0:ℝ) ((N n:ℝ)*Real.pi^2/36), (1:ℂ) ∂μ)) atTop
      (𝓝 (∫ u, heatTrace calculus rotor x (Real.sqrt u) h₀ /
        heatTrace calculus rotor x (Real.sqrt u) 0 ∂μ)) := by
  have den := integral_cut μ hu hN (F := fun _ _ => 1) (f := fun _ => 1)
    (.of_forall fun _ => ⟨measurable_const,fun _ _ => by simp⟩) (fun _ _ => tendsto_const_nhds)
  rw [integral_const,probReal_univ,one_smul] at den
  have num := integral_cut μ hu hN
    (F := fun n b => midpointWalk (N n) (m n) b (h n) / midpointWalk (N n) (m n) b 0)
    (f := fun u => heatTrace calculus rotor x (Real.sqrt u) h₀ /
      heatTrace calculus rotor x (Real.sqrt u) 0)
    (by
      filter_upwards [hN.eventually (eventually_ge_atTop 6), he, marks_interior hN hx hy hm]
        with n hs hev hi
      exact ⟨(midpointWalk_measurable hs hi.1 hi.2 _).div (midpointWalk_measurable hs hi.1 hi.2 _),
        fun b hb => midpointWalk_ratio_bound _ _ b _ hb hs hev hi.1 hi.2⟩)
    (fun u hp => (geometric_limit hN he hx hy (Real.sqrt_pos.mpr hp) hm (scaled_mesh hN _) hh).2.2.2)
  have hd := num.div den one_ne_zero
  rw [div_one] at hd
  exact hd

end Pendulum.Spherical
