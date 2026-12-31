module

public import Spherical.AngleMeasurable

/-!
# A fixed law of the scaled turning angle

Write u = N (π − β)². At each length discard the part of the law
outside the open physical interval and renormalize. The mass retained
tends to one for any probability law carried by the positive half-line.
The average here is of the ratio at each angle.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory

/-- The physical angle for the positive square-root branch. -/
def scaledAngle (N : ℕ) (u : ℝ) := Real.pi - Real.sqrt u / Real.sqrt N

/-- Restrict the law to physically accessible angles before averaging. -/
def angleCut (N : ℕ) (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  if scaledAngle N u ∈ Ioo 0 Real.pi then F (scaledAngle N u) else 0

def angleAverage (μ : Measure ℝ) (N : ℕ) (F : ℝ → ℂ) : ℂ :=
  (∫ u, angleCut N F u ∂μ) / ∫ u, angleCut N (fun _ => 1) u ∂μ

theorem scaled_mesh {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (ξ : ℝ) :
    Tendsto (fun n => Real.sqrt (N n) * (ξ / Real.sqrt (N n))) atTop (𝓝 ξ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact (mul_div_cancel₀ ξ (by positivity : Real.sqrt (N n) ≠ 0)).symm

theorem scaledAngle_mem {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, scaledAngle (N n) u ∈ Ioo 0 Real.pi := by
  have ht := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)).const_div_atTop
      (Real.sqrt u)
  filter_upwards [ht.eventually_lt_const Real.pi_pos,
    hN.eventually (eventually_gt_atTop 0)] with n hb hn
  exact ⟨sub_pos.mpr hb, sub_lt_self _ (by positivity)⟩

theorem angleCut_measurable (N : ℕ) {F : ℝ → ℂ}
    (hF : Measurable (fun b : Ioo (0:ℝ) Real.pi => F b)) : Measurable (angleCut N F) := by
  have hb : Measurable (scaledAngle N) := by unfold scaledAngle; fun_prop
  let S := scaledAngle N ⁻¹' Ioo 0 Real.pi
  have hf : Measurable (fun u : S => F (scaledAngle N u)) :=
    hF.comp ((hb.comp measurable_subtypeVal).subtype_mk (h := fun u : S => u.property))
  let _ : DecidablePred (· ∈ S) := fun u => inferInstanceAs (Decidable (scaledAngle N u ∈ Ioo 0 Real.pi))
  exact hf.dite (g := fun _ => 0) measurable_const (measurableSet_Ioo.preimage hb)

theorem angleCut_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ∫ u, angleCut (N n) (fun _ => 1) u ∂μ) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1:ℝ))
    (F := fun n => angleCut (N n) (fun _ => 1)) (f := fun _ => 1)
    (fun n => (angleCut_measurable _ measurable_const).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun u => by unfold angleCut; split <;> simp)
    (hu.mono fun u hp => tendsto_const_nhds.congr'
      ((scaledAngle_mem hN hp).mono fun n hn => (ite_eq_left hn).symm))
  simpa using h

private theorem average_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ᶠ n in atTop, Measurable (fun b : Ioo (0:ℝ) Real.pi => F n b) ∧
      ∀ b ∈ Ioo 0 Real.pi, ‖F n b‖ ≤ 1)
    (hf : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (scaledAngle (N n) u)) atTop (𝓝 (f u))) :
    Tendsto (fun n => angleAverage μ (N n) (F n)) atTop (𝓝 (∫ u, f u ∂μ)) := by
  have h : Tendsto (fun n => ∫ u, angleCut (N n) (F n) u ∂μ) atTop (𝓝 (∫ u, f u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (hF.mono fun n hn => (angleCut_measurable _ hn.1).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hF] with n hn
      apply Eventually.of_forall
      intro u
      unfold angleCut
      split
      next hb => exact hn.2 _ hb
      · simp
    · filter_upwards [hu] with u hp
      exact (hf u hp).congr' ((scaledAngle_mem hN hp).mono fun n hn => (ite_eq_left hn).symm)
  have hv := h.div (angleCut_mass μ hu hN) one_ne_zero
  rw [div_one] at hv
  exact hv

/-- The turning-angle remark of §S38, including the finite cutoff.
The law may have atoms, and the real source may converge along the sequence. -/
theorem midpoint_angle_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N m : ℕ → ℕ} {h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => angleAverage μ (N n) (fun b =>
      midpointWalk (N n) (m n) b (h n) / midpointWalk (N n) (m n) b 0)) atTop
      (𝓝 (∫ u, heatTrace calculus rotor x (Real.sqrt u) h₀ /
        heatTrace calculus rotor x (Real.sqrt u) 0 ∂μ)) := by
  apply average_limit μ hu hN
  · filter_upwards [hN.eventually (eventually_ge_atTop 6), he, marks_interior hN hx hy hm]
      with n hs hev hi
    exact ⟨(midpointWalk_measurable hs hi.1 hi.2 _).div (midpointWalk_measurable hs hi.1 hi.2 _),
      fun b hb => midpointWalk_ratio_bound _ _ b _ hb hs hev hi.1 hi.2⟩
  · intro u hp
    exact (geometric_limit hN he hx hy (Real.sqrt_pos.mpr hp) hm (scaled_mesh hN _) hh).2.2.2

/-- The corresponding angle average for either parity of the vertex source. -/
theorem vertex_angle_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    {N m : ℕ → ℕ} {h : ℕ → ℝ} {x h₀ : ℝ} {even : Bool}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hp : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => angleAverage μ (N n) (fun b =>
      vertexWalk (N n) (m n) b (h n) / vertexWalk (N n) (m n) b 0)) atTop
      (𝓝 (∫ u, vertexHeatTrace even x (Real.sqrt u) h₀ /
        heatTrace calculus rotor x (Real.sqrt u) 0 ∂μ)) := by
  apply average_limit μ hu hN
  · filter_upwards [hN.eventually (eventually_ge_atTop 6), he, marks_interior hN hx hy hm]
      with n hs hev hi
    exact ⟨(vertexWalk_measurable hs hi.1 hi.2 _).div (vertexWalk_measurable hs hi.1 hi.2 _),
      fun b hb => vertexWalk_ratio_bound _ _ b _ hb hs hev hi.1 hi.2⟩
  · intro u hpos
    exact vertex_ratio_limit hN he hp hx hy (Real.sqrt_pos.mpr hpos) hm (scaled_mesh hN _) hh

end Pendulum.Spherical
