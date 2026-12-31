module

public import Spherical.TraceBounds

/-!
# Finite and limiting normalizations in the bulk sum

The finite return mass and the free heat trace both cancel the singular
small-angle scale of the same exponential envelope. Keeping them distinct
allows both integration conventions in §S38.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

def freeMass (ξ : ℝ) : ℂ :=
  ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (ξ^2) l : ℝ) : ℂ)

theorem freeMass_measurable : Measurable freeMass := by
  apply Measurable.complex_ofReal
  apply Measurable.tsum
  intro l
  apply Continuous.measurable
  unfold freeHeat
  fun_prop

theorem freeMass_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < (freeMass ξ).re :=
  zero_lt_one.trans_le (free_trace_ge_one (pow_pos hξ 2))

theorem freeMass_ne {ξ : ℝ} (hξ : 0 < ξ) : freeMass ξ ≠ 0 := by
  intro he
  have := freeMass_pos hξ
  simp [he] at this

/-- The cutoff is in the slow step δ. For finite normalization we
divide by the return mass at the physical angle π−δ. Otherwise we
divide by the limiting free mass at ξ. -/
def bulkSample (finite : Bool) (N m : ℕ) (d h ξ : ℝ) : ℂ :=
  let δ := ξ / Real.sqrt N
  if 0 < δ ∧ δ ≤ d then
    midpointWalk N m (Real.pi-δ) h /
      (if finite then midpointWalk N m (Real.pi-δ) 0 else freeMass ξ)
  else 0

private theorem on_angle {S : Set ℝ} (F : ℝ → ℂ)
    (hF : Measurable (fun b : Ioo (0:ℝ) Real.pi => F b))
    {β : S → ℝ} (hβ : Measurable β) (hb : ∀ ξ, β ξ ∈ Ioo 0 Real.pi) :
    Measurable (fun ξ => F (β ξ)) :=
  hF.comp (hβ.subtype_mk (h := hb))

theorem bulkSample_measurable (finite : Bool) {N m : ℕ} (hs : 6 ≤ N) (hm : 0 < m)
    (hn : m < N) {d : ℝ} (hd : d ≤ Real.pi/4) (h : ℝ) :
    Measurable (bulkSample finite N m d h) := by
  let δ := fun ξ : ℝ => ξ / Real.sqrt N
  let S := {ξ : ℝ | 0 < δ ξ ∧ δ ξ ≤ d}
  have hδ : Measurable δ := measurable_id.div_const _
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hδ).inter (measurableSet_le hδ measurable_const)
  have hb (ξ : S) : Real.pi - δ ξ ∈ Ioo 0 Real.pi := by
    obtain ⟨h₁,h₂⟩ := ξ.property
    constructor <;> linarith
  have hβ : Measurable (fun ξ : S => Real.pi - δ ξ) :=
    measurable_const.sub (hδ.comp measurable_subtypeVal)
  have hA (a : ℝ) : Measurable (fun ξ : S => midpointWalk N m (Real.pi - δ ξ) a) :=
    on_angle (fun b => midpointWalk N m b a) (midpointWalk_measurable hs hm hn a) hβ hb
  apply measurable_of_restrict_of_restrict_compl hS
  · have H (ξ : S) : 0 < (ξ:ℝ) / Real.sqrt N ∧ (ξ:ℝ) / Real.sqrt N ≤ d := ξ.property
    change Measurable (fun ξ : S => bulkSample finite N m d h ξ)
    simp only [bulkSample, H]
    apply (hA h).div
    cases finite
    · exact freeMass_measurable.comp measurable_subtypeVal
    · exact hA 0
  · have H (ξ : ↥(Sᶜ)) : ¬ (0 < (ξ:ℝ) / Real.sqrt N ∧ (ξ:ℝ) / Real.sqrt N ≤ d) := ξ.property
    change Measurable (fun ξ : ↥(Sᶜ) => bulkSample finite N m d h ξ)
    simp only [bulkSample, H, ite_false]
    exact measurable_const

theorem bulkSample_limit (finite : Bool) {N m : ℕ → ℕ} {x ξ d : ℝ} (h : ℝ)
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (hd : 0 < d)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x)) :
    Tendsto (fun n => bulkSample finite (N n) (m n) d h ξ) atTop
      (𝓝 (heatTrace calculus rotor x ξ h / freeMass ξ)) := by
  let δ := fun n => ξ / Real.sqrt (N n)
  have ht : Tendsto δ atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)).const_div_atTop ξ
  obtain ⟨hA,hB,_⟩ := geometric_limit hN he hx hy hξ hm (scaled_mesh hN ξ)
    (tendsto_const_nhds (x := h))
  rw [(normalization hx hy hξ).1] at hB
  have hden : Tendsto (fun n => if finite then midpointWalk (N n) (m n) (Real.pi - δ n) 0
      else freeMass ξ) atTop (𝓝 (freeMass ξ)) := by
    cases finite
    · exact tendsto_const_nhds
    · exact hB
  refine (hA.div hden (freeMass_ne hξ)).congr' ?_
  filter_upwards [ht.eventually_le_const hd, hN.eventually (eventually_gt_atTop 0)] with n h₁ h₂
  exact (ite_eq_left (show 0 < δ n ∧ δ n ≤ d from ⟨by unfold δ; positivity,h₁⟩)).symm

def envelopeConstant : ℝ := 16 + 7168 / gap

theorem envelopeConstant_pos : 0 < envelopeConstant := by
  have := gap_pos
  unfold envelopeConstant
  positivity

theorem bulkSample_bound {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (finite : Bool) {N m : ℕ} {d ξ : ℝ},
      32 ≤ N → Even N → 0 < m → m < N → d ≤ Real.pi/4 → 0 < ξ →
      ‖bulkSample finite N m d h ξ‖ ≤ envelopeConstant * Real.exp (-c*ξ^2) := by
  obtain ⟨c,hc,hg⟩ := trace_envelope (abs_pos.mpr hh)
  refine ⟨c,hc,?_⟩
  intro finite N m d ξ hN he hm hn hd hξ
  have hC := envelopeConstant_pos
  unfold bulkSample
  dsimp only
  split
  next hv =>
    let δ := ξ / Real.sqrt N
    have hu := hv.2.trans hd
    have hp : 0 < N := by omega
    have hδ : N * δ^2 = ξ^2 := by
      unfold δ
      rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    have hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi :=
      ⟨sub_pos.mpr (lt_of_le_of_lt hu (by linarith [Real.pi_pos])), sub_lt_self _ hv.1⟩
    have hs : 6 ≤ N := by omega
    have hl : (1 + 1/ξ^2)/4 ≤
        ‖if finite then midpointWalk N m (Real.pi-δ) 0 else freeMass ξ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      cases finite
      · have hx : (0:ℝ) < 1/2 := by norm_num
        have hy : (1:ℝ)/2 < 1 := by norm_num
        have hz := heatTrace_lower hx hy hξ
        rwa [(normalization hx hy hξ).1] at hz
      · simp only [ite_true, midpointWalk_zero _ _ _ hm hn, closedWalk_free_trace _ hb _ hs]
        rw [← hδ]
        exact fullStep_trace_lower ⟨hv.1,by linarith [hb.1]⟩ hs he
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hl), mul_right_comm]
    have ht := hg hN he hm hn hv.1 hu (le_refl |h|)
    rw [hδ] at ht
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_right ((traceScale_le (pow_pos hξ 2)).trans
      (mul_le_mul_of_nonneg_left hl hC.le)) (Real.exp_pos _).le
  · rw [norm_zero]
    positivity

end Pendulum.Spherical
