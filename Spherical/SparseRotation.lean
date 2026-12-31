module

public import Spherical.PathProbability

/-!
# Rotation of vertex factors along a common field

The closed polygon law is invariant under a simultaneous rotation at every
vertex. Rotate the physical field into the polar direction while retaining
the same sup norm at each site.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace

theorem sparse_rotation {N : ℕ} {β b : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (he : Even N) (e : Point) (f : Fin N → C(Point,ℂ)) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    ∃ g : Fin N → C(Point,ℂ), (∀ i x, ‖g i x‖ ≤ 1) ∧
      (∀ i, (∀ x : Point, f i x = Complex.exp (Complex.I * ↑(b * ⟪e.val,x.val⟫))) →
        g i = phaseFun (2*b)) ∧
      (∫ X, ∏ i, f i (X i) ∂closedPathProbability β hb N hs he) =
        (∫ X, ∏ i, g i (X i) ∂closedPathProbability β hb N hs he) := by
  let g : Fin N → C(Point,ℂ) := fun i =>
    ⟨fun x => f i (act (frame e)⁻¹ x),(f i).continuous.comp (act_right _)⟩
  refine ⟨g,fun i x => hf i _,?_,?_⟩
  · intro i hi
    ext x
    change f i (act (frame e)⁻¹ x) = _
    rw [hi,← height_frame,← act_mul,mul_inv_cancel,act_one,phaseFun_apply]
    unfold scale
    push_cast
    congr 1
    ring
  · have hp := closedPathProbability_preserving β hb N hs he (frame e)⁻¹
    have hc : Continuous (fun X : Polygon N => ∏ i, f i (X i)) := by fun_prop
    exact (by
      rw [hp.map_eq] : (∫ X, ∏ i, f i (X i) ∂closedPathProbability β hb N hs he) =
        (∫ X, ∏ i, f i (X i) ∂(closedPathProbability β hb N hs he).map
          (rotatePath N (frame e)⁻¹))).trans
      (integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable)

theorem sparse_axis (e : Point) (a z : ℝ) :
    ∃ b : ℝ, ∃ u : Point, |a| - |z| ≤ |b| ∧ ∀ x : Point,
      a * ⟪north.val,x.val⟫ + z * ⟪e.val,x.val⟫ = b * ⟪u.val,x.val⟫ := by
  have h : ∃ u : Point, a • north.val + z • e.val = ‖a • north.val + z • e.val‖ • u.val := by
    generalize a • north.val + z • e.val = v
    by_cases hv : v = 0
    · exact ⟨north,by simp [hv]⟩
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    refine ⟨⟨‖v‖⁻¹ • v,by simpa using hn⟩,?_⟩
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
  obtain ⟨u,hu⟩ := h
  refine ⟨‖a • north.val + z • e.val‖,u,?_,fun x => ?_⟩
  · have h₁ := norm_sub_le (a • north.val + z • e.val) (z • e.val)
    rw [add_sub_cancel_right, norm_smul, norm_smul z, point_norm, point_norm, mul_one,
      mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at h₁
    rw [abs_norm]
    exact sub_le_iff_le_add.mpr h₁
  · simpa only [inner_add_left,real_inner_smul_left] using
      congrArg (fun v => ⟪v,x.val⟫) hu

end Pendulum.Spherical
