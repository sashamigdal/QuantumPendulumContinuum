module

public import Spherical.SharpPairFrame
public import Spherical.PhaseFunction
public import Spherical.Block

/-!
# Pointwise comparison on continuous functions on the unit sphere

Both averages are evaluated at the same endpoints. Reflecting the
middle point leaves the two-angle integral invariant, and cancels
the first order term in the phase before the norm is taken.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.SharpPair
open MeasureTheory Real TangentFrame
open scoped RealInnerProductSpace

/-- Apply the two conjugated steps in physical space. -/
def tilted (δ b : ℝ) (f : C(Point,ℂ)) : C(Point,ℂ) :=
  phaseFun b * average δ (phaseFun (-b) * (phaseFun (-b) * average δ (phaseFun b * f)))

/-- The modulus, included in ℂ so the same free averaging operator acts on it. -/
def absolute (f : C(Point,ℂ)) : C(Point,ℂ) :=
  ⟨fun x => (‖f x‖ : ℂ), f.continuous.norm.ofReal⟩

private theorem product_phase (b : ℝ) (x y z : Point) :
    phaseFun b x * (phaseFun (-b) y * (phaseFun (-b) y * phaseFun b z)) =
      pathPhase b north.val x.val y.val z.val := by
  simp only [phaseFun_apply, ← Complex.exp_add, pathPhase, inner_add_right, north, axis_inner]
  congr 1
  unfold scale height
  push_cast
  ring

private def phaseAt (δ b : ℝ) (x : Point) (t : Circle × Circle) :=
  pathPhase b north.val x.val ((chart x).mid δ t.2) (endpoint x δ t.2 t.1).val

private theorem phaseAt_cont (δ b : ℝ) (x : Point) : Continuous (phaseAt δ b x) := by
  have hm := (chart x).mid_cont δ
  have ha := (endpoint_cont x δ).subtypeVal
  unfold phaseAt pathPhase
  fun_prop

private theorem tilted_integral (δ b : ℝ) (x : Point) (f : C(Point,ℂ)) :
    tilted δ b f x = ∫ t, phaseAt δ b x t * f (endpoint x δ t.2 t.1) ∂angles := by
  have hi := ((phaseAt_cont δ b x).mul (f.continuous.comp (endpoint_cont x δ))).integrable_of_hasCompactSupport
    (μ := direction.prod direction) (.of_compactSpace _)
  erw [angles, integral_prod_symm _ hi, tilted, mul_apply, average_apply,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_apply, mul_apply, endpoint_avg,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Pi.mul_apply, Function.comp_apply, mul_apply, phaseAt, chart_mid, ← product_phase, mul_assoc]

private theorem free_integral (δ : ℝ) (x : Point) (f : C(Point,ℂ)) :
    average δ (average δ f) x = ∫ t, f (endpoint x δ t.2 t.1) ∂angles := by
  have hi := (f.continuous.comp (endpoint_cont x δ)).integrable_of_hasCompactSupport
    (μ := direction.prod direction) (.of_compactSpace _)
  erw [angles, integral_prod_symm _ hi, average_apply]
  apply integral_congr_ae
  filter_upwards with u
  exact endpoint_avg x δ u f

/-- The mirror argument operates on the sphere itself. It needs no choice
of a continuous extension of a test function to ambient space. -/
theorem continuous_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ π / 4)
    (b : ℝ) (x : Point) (f : C(Point,ℂ)) :
    ‖tilted δ b f x - average δ (average δ f) x‖ ≤
      comparisonCoeff b δ * (average δ (average δ (absolute f)) x).re := by
  let F := chart x
  let V := fun t : Circle × Circle => f (endpoint x δ t.2 t.1)
  let P := phaseAt δ b x
  let R := fun t : Circle × Circle =>
    pathPhase b north.val x.val (reflectMid δ x.val (F.mid δ t.2)
      (F.arrival δ t.2 t.1)) (F.arrival δ t.2 t.1)
  have hV : Continuous V := f.continuous.comp (endpoint_cont x δ)
  have hP : Continuous P := phaseAt_cont δ b x
  have hR : Continuous R := by
    have hm := F.reflected_cont δ hd.le hu
    have ha := F.arrival_cont δ
    change Continuous (fun t : Circle × Circle =>
      pathPhase b north.val x.val (reflectMid δ F.x (F.mid δ t.2)
        (F.arrival δ t.2 t.1)) (F.arrival δ t.2 t.1))
    unfold pathPhase
    fun_prop
  have int {A : Circle × Circle → ℂ} (hA : Continuous A) : Integrable A angles :=
    hA.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmirror : (∫ t, R t * V t ∂angles) = ∫ t, P t * V t ∂angles := by
    erw [angles, integral_prod _ (show Integrable _ (direction.prod direction) from int (hR.mul hV)),
      integral_prod _ (show Integrable _ (direction.prod direction) from int (hP.mul hV))]
    simp only [Pi.mul_apply]
    rw [← integral_inv_eq_self (fun w => ∫ u, P (w,u) * V (w,u) ∂direction) direction]
    apply integral_congr_ae
    filter_upwards with w
    rw [← integral_mul_right_eq_self (μ := direction) (fun u => P (w⁻¹,u) * V (w⁻¹,u))
      (rotateDir δ w hd.le hu)]
    apply integral_congr_ae
    filter_upwards with u
    have he : endpoint x δ (u * rotateDir δ w hd.le hu) w⁻¹ = endpoint x δ u w :=
      Subtype.ext (F.arrival_mirror δ u w hd.le hu)
    simp only [P, R, V, phaseAt, he, F, (chart x).mid_mirror δ u w hd.le hu]
    rfl
  have hm : (∫ t, P t * V t ∂angles) =
      ∫ t, (P t * V t + R t * V t) / 2 ∂angles := by
    erw [integral_div, integral_add (int (hP.mul hV)) (int (hR.mul hV))]
    simp only [Pi.mul_apply, hmirror]
    ring
  have hi : Integrable (fun t => (P t * V t + R t * V t) / 2) angles := int (by fun_prop)
  rw [tilted_integral, free_integral, free_integral]
  change ‖(∫ t, P t * V t ∂angles) - ∫ t, V t ∂angles‖ ≤
    comparisonCoeff b δ * (∫ t, (↑‖V t‖ : ℂ) ∂angles).re
  rw [hm, ← integral_sub hi (int hV), integral_complex_ofReal, Complex.ofReal_re,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((int hV).norm.const_mul _)
  filter_upwards with t
  rw [← add_mul, mul_div_right_comm, ← sub_one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((F.is_path δ t.2 t.1).phase_bound hd.le hu (point_norm north) b) (norm_nonneg _)

end Pendulum.Spherical.SharpPair
