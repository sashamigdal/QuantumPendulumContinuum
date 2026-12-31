module

public import Spherical.GeoAverage
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The fixed-angle transition probability

The parameter circle covers the entire prescribed latitude, including
the degenerate cases. The probability has that latitude as its support
and is equivariant under every orthogonal transformation.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Real TangentFrame
open scoped RealInnerProductSpace

private theorem polar_of_height (β : ℝ) (y : Point) (h : height y = cos β) :
    ∃ u : Circle, polar β u = y := by
  have ht := height_horizontal_sq y
  rw [h] at ht
  have hw : ‖horizontal y‖ = |sin β| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs]
    linarith [sin_sq_add_cos_sq β]
  by_cases hs : sin β = 0
  · rw [hs, abs_zero] at hw
    refine ⟨1, point_ext ?_ ?_⟩
    · rw [height_polar, h]
    · rw [horizontal_polar, hs, Complex.ofReal_zero, zero_mul, norm_eq_zero.mp hw]
  · let u : Circle := ⟨horizontal y / sin β, by
      change horizontal y / sin β ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, hw, div_self (abs_ne_zero.mpr hs)]⟩
    refine ⟨u, point_ext ?_ ?_⟩
    · rw [height_polar, h]
    · rw [horizontal_polar]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs)

theorem neighbor_range (x : Point) (β : ℝ) :
    Set.range (neighbor x β) = {y : Point | ⟪x.val, y.val⟫ = cos β} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact neighbor_inner x β u
  · intro h
    have ht : height (act (frame x)⁻¹ y) = cos β := by
      rw [show height (act (frame x)⁻¹ y) = ⟪north.val, (act (frame x)⁻¹ y).val⟫ from
        (axis_inner 0 _).symm, ← Unitary.inner_map_map (frame x), frame_north,
        ← act_val, ← act_mul, mul_inv_cancel, act_one]
      exact h
    obtain ⟨u, hu⟩ := polar_of_height β _ ht
    exact ⟨u, by rw [neighbor, hu, ← act_mul, mul_inv_cancel, act_one]⟩

def stepLaw (x : Point) (β : ℝ) : Measure Point := direction.map (neighbor x β)

instance (x : Point) (β : ℝ) : IsProbabilityMeasure (stepLaw x β) :=
  (Measure.isProbabilityMeasure_map_iff (neighbor_continuous x β).aemeasurable).mpr inferInstance

theorem stepLaw_integral (x : Point) (β : ℝ) {f : Point → ℂ} (hf : Measurable f) :
    (∫ y, f y ∂stepLaw x β) = avgFun β f x :=
  integral_map (neighbor_continuous x β).aemeasurable hf.aestronglyMeasurable

theorem stepLaw_act (g : Frame) (x : Point) (β : ℝ) :
    MeasurePreserving (act g) (stepLaw x β) (stepLaw (act g x) β) := by
  refine ⟨(act_right g).measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  rw [integral_map (act_right g).aemeasurable f.continuous.aestronglyMeasurable]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal,
    stepLaw_integral x β (f := fun y => (f (act g y) : ℂ))
      (f.continuous.ofReal.comp (act_right g)).measurable,
    stepLaw_integral (act g x) β (f := fun y => (f y : ℂ)) f.continuous.ofReal.measurable,
    avgFun_act]
  rfl

theorem stepLaw_support (x y : Point) (β : ℝ) :
    (∀ U : Set Point, IsOpen U → y ∈ U → 0 < stepLaw x β U) ↔
      ⟪x.val, y.val⟫ = cos β := by
  rw [← Set.mem_ofPred_eq (p := fun z : Point => ⟪x.val,z.val⟫ = cos β), ← neighbor_range]
  constructor
  · intro h
    by_contra hn
    have ho := (isCompact_range (neighbor_continuous x β)).isClosed.isOpen_compl
    have ht := h _ ho hn
    rw [stepLaw, Measure.map_apply (neighbor_continuous x β).measurable ho.measurableSet,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at ht
    exact lt_irrefl _ ht
  · rintro ⟨u, rfl⟩ U ho hu
    rw [stepLaw, Measure.map_apply (neighbor_continuous x β).measurable ho.measurableSet]
    exact (ho.preimage (neighbor_continuous x β)).measure_pos direction ⟨u, hu⟩

end Pendulum.Spherical
