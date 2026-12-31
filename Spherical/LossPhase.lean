module

public import Spherical.FieldRotation
public import Spherical.GeoTurn

/-!
# Energy loss under a Lipschitz phase

The conditional variance at each starting vertex is bounded using the
initial phase times the average of the unweighted function as a trial
center. For a rotated polar phase, the Lipschitz bound gains the angle
of the rotation.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped RealInnerProductSpace

def phaseShift (g : Frame) (θ b : ℝ) : C(Point,ℂ) :=
  pull (g⁻¹*turnFrame (Circle.exp θ)*g) (phaseFun (2*b)) * phaseFun (2*(-b))

theorem phaseShift_apply (g : Frame) (θ b : ℝ) (x : Point) :
    phaseShift g θ b x = Complex.exp (Complex.I * ↑(b *
      (height (act (g⁻¹*turnFrame (Circle.exp θ)*g) x) - height x))) := by
  simp only [phaseShift,pull,mul_apply,ContinuousMap.coe_mk,phaseFun_apply,← Complex.exp_add]
  congr 1
  unfold scale
  push_cast
  ring

theorem phaseShift_unit (g : Frame) (θ b : ℝ) (x : Point) : ‖phaseShift g θ b x‖ = 1 := by
  simp [phaseShift_apply,Complex.norm_exp]

private theorem loss_circ_integrable {E : Type} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f direction :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem loss_center {f : Circle → ℂ} (hf : Continuous f) (a : ℂ) :
    (∫ u, ‖f u - a‖^2 ∂direction) =
      (∫ u, ‖f u‖^2 ∂direction) - ‖∫ v, f v ∂direction‖^2 +
        ‖(∫ v, f v ∂direction)-a‖^2 := by
  have h := loss_circ_integrable (show Continuous (fun u => (2:ℝ) * ⟪a,f u⟫) by fun_prop)
  have hs : Integrable (fun x => ‖f x‖^2) direction := loss_circ_integrable (hf.norm.pow 2)
  simp_rw [norm_sub_sq_real, real_inner_comm a _]
  rw [integral_add (hs.sub' h) (integrable_const _),integral_sub hs h,integral_const_mul,
    integral_inner (𝕜 := ℝ) (loss_circ_integrable hf),integral_const,probReal_univ,one_smul]
  ring

private theorem loss_trial {f g : Circle → ℂ} {a : ℂ} {d : ℝ}
    (hf : Continuous f) (hg : Continuous g) (ha : ‖a‖ = 1) (h : ∀ u, ‖g u - a‖ ≤ d) :
    (∫ u, ‖g u * f u‖^2 ∂direction) - ‖∫ u, g u * f u ∂direction‖^2 ≤
      2 * ((∫ u, ‖f u‖^2 ∂direction) - ‖∫ u, f u ∂direction‖^2) +
      2 * d^2 * (∫ u, ‖f u‖^2 ∂direction) := by
  let b := ∫ v, f v ∂direction
  have h₁ := loss_center (show Continuous (fun u => g u * f u) from hg.mul hf) (a*b)
  have h₂ := loss_center hf b
  rw [show (∫ v, f v ∂direction)-b = 0 by exact sub_self _,norm_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero] at h₂
  refine (le_add_of_nonneg_right (sq_nonneg _)).trans (h₁.ge.trans ?_)
  rw [← h₂,← integral_const_mul (2:ℝ),← integral_const_mul (2*d^2),← integral_add
    ((loss_circ_integrable (by fun_prop)).const_mul _)
    ((loss_circ_integrable (by fun_prop)).const_mul _)]
  refine integral_mono (loss_circ_integrable (by fun_prop)) (loss_circ_integrable (by fun_prop)) ?_
  intro u
  have h₃ : ‖g u * f u - a*b‖ ≤ ‖f u-b‖ + d * ‖f u‖ := by
    rw [show g u * f u - a*b = a*(f u-b) + (g u-a)*f u by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,ha,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h u) (norm_nonneg _))
  dsimp only
  refine (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans ?_
  nlinarith only [sq_nonneg (‖f u-b‖ - d * ‖f u‖)]

private theorem loss_neighbor (β : ℝ) (f : C(Point,ℂ)) :
    (∫ x, ‖f x‖^2 ∂uniform) = ∫ x, ∫ u, ‖f (neighbor x β u)‖^2 ∂direction ∂uniform ∧
    Integrable (fun x => ∫ u, ‖f (neighbor x β u)‖^2 ∂direction) uniform := by
  have hi : Integrable (fun x => ‖f x‖^2) uniform :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun p : Point × Circle => ‖f (neighbor p.1 β p.2)‖^2) (uniform.prod direction) :=
    ((neighbor_preserving β).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨?_,hj.integral_prod_left⟩
  conv_lhs => rw [← (neighbor_preserving β).map_eq]
  erw [integral_map (neighbor_measurable β).aemeasurable
    (by rw [(neighbor_preserving β).map_eq]; exact hi.aestronglyMeasurable), integral_prod _ hj]

private theorem loss_phase_c {β s : ℝ} (hd : 0 < β) (hs : 0 ≤ s) (F f : C(Point,ℂ))
    (hF : ∀ x, ‖F x‖ = 1) (hl : ∀ x y : Point, ‖F x - F y‖ ≤ s*‖x.val-y.val‖) :
    ‖transformC (F*f)‖^2 - ‖transformC (average β (F*f))‖^2 ≤
      2*(‖transformC f‖^2 - ‖transformC (average β f)‖^2) + 2*(β*s*‖transformC f‖)^2 := by
  have hi (g : C(Point,ℂ)) : Integrable (fun x => ‖average β g x‖^2) uniform :=
    ((average β g).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨h₁,h₂⟩ := loss_neighbor β (F*f)
  obtain ⟨h₃,h₄⟩ := loss_neighbor β f
  rw [mul_pow (β*s), transformC_norm_sq,transformC_norm_sq,transformC_norm_sq,transformC_norm_sq,
    h₁,h₃,← integral_sub h₂ (hi _),← integral_sub h₄ (hi _),← mul_assoc (2:ℝ) ((β*s)^2),
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((h₄.sub' (hi _)).const_mul _) (h₄.const_mul _)]
  refine integral_mono (h₂.sub' (hi _)) (((h₄.sub' (hi _)).const_mul _).add (h₄.const_mul _)) ?_
  intro x
  refine loss_trial (f.continuous.comp (neighbor_continuous x β))
    (F.continuous.comp (neighbor_continuous x β)) (hF x) ?_
  intro u
  refine (hl (neighbor x β u) x).trans ?_
  rw [mul_comm β]
  apply mul_le_mul_of_nonneg_left _ hs
  apply le_of_sq_le_sq _ hd.le
  rw [norm_sub_rev,norm_sub_sq_real,neighbor_inner,point_norm,point_norm]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := β)]

/-- The extra energy cost of a unit phase depends on its oscillation
over a single step. -/
theorem stepLoss_lipschitz {β s : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4) (hs : 0 ≤ s)
    (F : C(Point,ℂ)) (hF : ∀ x, ‖F x‖ = 1)
    (hl : ∀ x y : Point, ‖F x - F y‖ ≤ s*‖x.val-y.val‖) (v : Modes) :
    stepLoss β ((Weight.ofC F).matrix v)^2 ≤ 2*stepLoss β v ^ 2 + 2 * (β*s*‖v‖)^2 := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by unfold stepLoss; fun_prop) (by unfold stepLoss; fun_prop)
  | ih f =>
    have he : (Weight.ofC F).matrix (transformC f) = transformC (F*f) := Weight.matrix_ofC _ _
    rw [he,stepLoss_sq,stepLoss_sq,← transformC_step hd hu,← transformC_step hd hu]
    exact loss_phase_c hd hs F f hF hl

theorem turnFrame_displacement (θ : ℝ) (v : Space) :
    ‖(turnFrame (Circle.exp θ)).val v - v‖ ≤ |θ| * ‖v‖ := by
  let u := Circle.exp θ
  have h₀ : ((turnFrame u).val v) 0 = v 0 := by
    change (v 0 • north.val + tangent ((u : ℂ) * plane v)) 0 = _
    simp [tangent,north,axis,EuclideanSpace.single]
  have h₁ : plane ((turnFrame u).val v) = (u : ℂ) * plane v := by
    change plane (v 0 • north.val + tangent ((u : ℂ) * plane v)) = _
    generalize (u : ℂ) * plane v = z
    simp [plane,north,tangent,axis,EuclideanSpace.single]
  have h₂ : plane ((turnFrame u).val v - v) = ((u:ℂ)-1) * plane v := by
    rw [sub_mul,one_mul,← h₁]
    simp only [plane,PiLp.sub_apply,Complex.ofReal_sub]
    ring
  have hp : ‖plane v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [plane_norm v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hu : ‖(u:ℂ)-1‖ ≤ |θ| := by
    unfold u
    rw [Circle.coe_exp,mul_comm,← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  change ‖(turnFrame u).val v - v‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm,PiLp.sub_apply,h₀,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,h₂,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hu hp (norm_nonneg _) (abs_nonneg _)) _

theorem spin_displacement (g : Frame) (θ : ℝ) (v : Space) :
    ‖(g⁻¹ * turnFrame (Circle.exp θ) * g).val v - v‖ ≤ |θ| *‖v‖ := by
  have he : (g⁻¹).val (g.val v) = v := by
    change (g⁻¹*g).val v = v
    rw [inv_mul_cancel]
    rfl
  change ‖(g⁻¹).val ((turnFrame (Circle.exp θ)).val (g.val v)) - v‖ ≤ _
  conv_lhs => rhs; rw [← he]
  rw [← map_sub,Unitary.norm_map,he]
  exact (turnFrame_displacement θ (g.val v)).trans_eq (by rw [Unitary.norm_map])

private theorem loss_exp_sub (a b : ℝ) :
    ‖Complex.exp (Complex.I * ↑a) - Complex.exp (Complex.I * ↑b)‖ ≤ |a-b| := by
  have he : Complex.exp (Complex.I * ↑a) - Complex.exp (Complex.I * ↑b) =
      (Complex.exp (Complex.I * ↑(a-b))-1) * Complex.exp (Complex.I * ↑b) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub,mul_sub,sub_add_cancel]
  rw [he,norm_mul,show ‖Complex.exp (Complex.I * ↑b)‖ = 1 by simp [Complex.norm_exp],
    mul_one,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem spin_phase_lipschitz (g : Frame) (θ b : ℝ) :
    ∀ x y : Point, ‖(phaseShift g θ b) x - (phaseShift g θ b) y‖ ≤
      (|b| *|θ|)*‖x.val-y.val‖ := by
  intro x y
  rw [phaseShift_apply,phaseShift_apply]
  refine (loss_exp_sub _ _).trans ?_
  rw [← mul_sub,abs_mul,mul_assoc |b|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let R := g⁻¹ * turnFrame (Circle.exp θ) * g
  have h := abs_real_inner_le_norm (axis 0) (R.val (x.val-y.val) - (x.val-y.val))
  rw [axis_norm,one_mul] at h
  apply le_trans _ (h.trans (spin_displacement g θ _))
  rw [map_sub,inner_sub_right,inner_sub_right,inner_sub_right]
  simp only [axis_inner,act_val,height,R]
  exact le_of_eq (congrArg abs (by ring))

open scoped InnerProductSpace ComplexConjugate

theorem phaseShift_isometry (g : Frame) (θ b : ℝ) (v : Modes) :
    ‖(Weight.ofC (phaseShift g θ b)).matrix v‖ = ‖v‖ := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    have he : (Weight.ofC (phaseShift g θ b)).matrix (transformC f) =
        transformC (phaseShift g θ b * f) := Weight.matrix_ofC _ _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [he,transformC_norm_sq,transformC_norm_sq]
    simp only [mul_apply,norm_mul,phaseShift_unit,one_mul]

theorem phaseShift_adjoint (g : Frame) (θ b : ℝ) (u v : Modes) :
    ⟪(Weight.ofC (phaseShift g θ b)).matrix u,v⟫_ℂ =
      ⟪u,(Weight.ofC (phaseShift g θ (-b))).matrix v⟫_ℂ := by
  induction u using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    induction v using transformC_dense.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih k =>
      change ⟪(Weight.ofC _).matrix (fourier (includeC f)),fourier (includeC k)⟫_ℂ =
        ⟪fourier (includeC f),(Weight.ofC _).matrix (fourier (includeC k))⟫_ℂ
      rw [Weight.matrix_ofC,Weight.matrix_ofC,LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.inner_map_map,includeC_inner,includeC_inner]
      apply integral_congr_ae
      filter_upwards with x
      simp only [mul_apply,map_mul,phaseShift_apply,← Complex.exp_conj,Complex.conj_I,
        Complex.conj_ofReal,neg_mul,Complex.ofReal_neg,mul_neg]
      ring

end Pendulum.Spherical
