module

public import Spherical.ShortArc
public import Spherical.FastBlock

/-!
# Moving a Lipschitz multiplier to the end of a block

The mean square displacement of the open walk controls the commutator
even with arbitrarily large intervening fields.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

private theorem bound_endpoint (β : ℝ) (L : List C(Point,ℂ))
    (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (F : C(Point,ℂ)) {K : ℝ} (hk : 0 ≤ K)
    (hl : ∀ x y : Point, ‖F x - F y‖ ≤ K*‖x.val-y.val‖)
    (f : C(Point,ℂ)) (x : Point) :
    ‖openWord β L (F*f) x - F x * openWord β L f x‖^2 ≤
      (2-2*Real.cos β ^ L.length) * freeEndpoint β L.length (endpointNormSq ((K:ℂ) • f)) x := by
  have h := fun hf => openWord_cauchy β L hL (F*f - F x • f)
    (displacementSq 1 x) (endpointNormSq ((K:ℂ) • f)) hf x
  rw [openWord_sub,freeEndpoint_displacement _ _ (by norm_num),real_inner_self_eq_norm_sq,
    point_norm,one_pow,mul_one,mul_one] at h
  apply h
  intro r hr y
  simp only [sub_apply,mul_apply,smul_apply,smul_eq_mul,← sub_mul,norm_mul,
    displacementSq,endpointNormSq,ContinuousMap.coe_mk,one_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
  have h₁ := mul_le_mul_of_nonneg_right (hl y x) (norm_nonneg (f y))
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*r)).trans
    (by nlinarith only [sq_nonneg (r*‖y.val-x.val‖-K*‖f y‖)])

theorem phase_arc_commutator {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (b : ℝ) (j : ℕ)
    (F : C(Point,ℂ)) {K : ℝ} (hk : 0 ≤ K) (hl : ∀ x y : Point, ‖F x - F y‖ ≤ K*‖x.val-y.val‖) :
    ‖physicalStep β b ^ j * vertexOp F - vertexOp F * physicalStep β b ^ j‖ ≤
      β * Real.sqrt j * K := by
  let L := List.replicate j (phaseFun (2*b))
  have hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1 := by
    intro w hw x
    rw [(List.mem_replicate.mp hw).2]
    simp [phaseFun_apply,Complex.norm_exp,scale]
  have he : matrixWord β (L.map vertexOp) = physicalStep β b ^ j := by
    have he' : vertexOp (phaseFun (2*b)) = phase (2*b) := phase_matrix _
    simp only [L,List.map_replicate,he',physical_word]
  have hj : L.length = j := List.length_replicate
  have h₀ : 0 ≤ 2-2*Real.cos β ^ L.length := by
    have hc := pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β) (n := L.length)
    rw [← abs_pow] at hc
    linarith [(le_abs_self _).trans hc]
  rw [← he,← hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (short_displacement_radius hb.1.le L.length) hk)
  apply opNorm_le_bound _ (by positivity)
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    let G := openWord β L (F * f) - F * openWord β L f
    have hm (f : C(Point,ℂ)) : transformC (F*f) = vertexOp F (transformC f) :=
      (Weight.matrix_ofC _ _).symm
    have ht : (matrixWord β (L.map vertexOp) * vertexOp F -
        vertexOp F * matrixWord β (L.map vertexOp)) (transformC f) = transformC G := by
      unfold G
      rw [map_sub,transformC_openWord _ hb,hm,hm,transformC_openWord _ hb]
      rfl
    have he' : ‖transformC ((K:ℂ) • f)‖ = K*‖transformC f‖ := by
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
    rw [ht,mul_assoc,← he']
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h₀,transformC_norm_sq,transformC_norm_sq]
    change _ ≤ _ * ∫ x, endpointNormSq ((K:ℂ) • f) x ∂uniform
    rw [← freeEndpoint_integral β L.length _,← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    exact .of_forall fun x => bound_endpoint β L hL F hk hl f x

end Pendulum.Spherical
