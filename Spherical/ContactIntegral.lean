module

public import Spherical.ContactReduction
public import Spherical.TraceBounds

/-!
# The contact integral and the integrated remainder

The scale in the following inequality tends to zero with π−β and 1/N.
There is no angular restriction on the field and no lower separation
condition for this estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

@[fun_prop] theorem leadingWeight_continuous (N m : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => leadingWeight m β X) := by
  simp only [leadingWeight, MarkEdge.radial, MarkEdge.curl_dot, MarkEdge.increment,
    MarkEdge.centered, MarkEdge.mid, MarkEdge.jump, markEdge]
  fun_prop

/-- The unnormalized expectation with the physical vertex phase. -/
def weightedVertex {N : ℕ} (m : ℕ) (β h : ℝ) (e : Point) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (F : Polygon N → ℝ) : ℂ :=
  ∫ X, (F X : ℂ) * vertexObservable N m β h e X ∂closedPathMeasure β hb N hs

theorem contact_integral_bound {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (hm : m ≤ N) (hu : contactScale β ≤ 1) (h : ℝ) (e : Point) :
    ‖(N:ℂ) * (weightedVertex m β h e hb hs (pairWeight m β) -
        weightedVertex m β h e hb hs (leadingWeight m β))‖ ≤
      16*(contactScale β + 1/N)*((closedPathMeasure β hb N hs).real Set.univ +
        (N:ℝ)^2 * ∫ X, ‖polygonMean β X‖^2 ∂closedPathMeasure β hb N hs) := by
  let μ := closedPathMeasure β hb N hs
  let V := vertexObservable N m β h e
  have hV (X : Polygon N) : ‖V X‖ = 1 := by
    simp [V,vertexObservable,Complex.norm_exp]
  have hi (F : Polygon N → ℝ) (hf : Continuous F) :
      Integrable (fun X => (F X : ℂ) * V X) μ :=
    (hf.ofReal.mul V.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : Integrable (fun X : Polygon N => ‖polygonMean β X‖^2) μ :=
    ((polygonMean_continuous N β).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  let D := 16*(contactScale β + 1/N)
  have hg := (integrable_const (μ := μ) (1:ℝ)).add (ha.const_mul ((N:ℝ)^2))
  have h₁ := hi _ (pairWeight_continuous N m β)
  have h₂ := hi _ (leadingWeight_continuous N m β)
  have he : (∫ X, D*(1+(N:ℝ)^2*‖polygonMean β X‖^2) ∂μ) =
      D*(μ.real Set.univ + (N:ℝ)^2 * ∫ X, ‖polygonMean β X‖^2 ∂μ) := by
    rw [integral_const_mul, integral_add (integrable_const _) (ha.const_mul _),
      integral_const, smul_eq_mul, mul_one, integral_const_mul]
  unfold weightedVertex
  rw [← integral_sub h₁ h₂, ← integral_const_mul, ← he]
  refine norm_integral_le_of_norm_le (hg.const_mul D) ?_
  filter_upwards [pairWeight_remainder hb hs hm hu] with X hx
  simp only [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, hV, mul_one]
  exact hx

end Pendulum.Spherical
