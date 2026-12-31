module

public import Spherical.ShortArc
public import Spherical.TraceEnvelope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Moving a large endpoint field past an edge difference

On a single step the coordinate changes by at most δ and the phase
changes by at most |a|δ. The resulting double commutator therefore costs
|a|δ² in operator norm, with no boundedness assumption on the field.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame ContinuousLinearMap
open scoped RealInnerProductSpace

private theorem coord_neighbor {δ : ℝ} (hd : 0 < δ) (e x : Point) (u : Circle) :
    |⟪e.val,(neighbor x δ u).val⟫ - ⟪e.val,x.val⟫| ≤ δ := by
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [point_norm,one_mul,norm_sub_rev]
  apply le_of_sq_le_sq _ hd.le
  rw [norm_sub_sq_real,point_norm,point_norm,neighbor_inner]
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

private theorem phase_neighbor {δ : ℝ} (hd : 0 < δ) (a : ℝ) (x : Point) (u : Circle) :
    ‖phaseFun a (neighbor x δ u) - phaseFun a x‖ ≤ |a| * δ := by
  let y := neighbor x δ u
  let t := a/2 * (height y - height x)
  have hh : |height y - height x| ≤ δ := by
    simpa only [north,axis_inner,height,y] using coord_neighbor hd north x u
  have h : phaseFun a y - phaseFun a x =
      phaseFun a x * (Complex.exp (Complex.I * (t:ℂ)) - 1) := by
    rw [mul_sub,mul_one,phaseFun_apply,phaseFun_apply,← Complex.exp_add]
    unfold t scale
    push_cast
    ring_nf
  rw [h,norm_mul,phaseFun_apply,Complex.norm_exp]
  have hu : (scale a * (height x:ℂ)).re = 0 := by simp [scale]
  rw [hu,Real.exp_zero,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_div,Nat.abs_ofNat]
  linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg a),mul_nonneg (abs_nonneg a) hd.le]

private def commFun (δ a : ℝ) (e : Point) (f : C(Point,ℂ)) :=
  average δ (coordFun e * (phaseFun a * f)) - coordFun e * average δ (phaseFun a * f) -
    phaseFun a * (average δ (coordFun e * f) - coordFun e * average δ f)

private theorem comm_pointwise {δ : ℝ} (hd : 0 < δ) (a : ℝ) (e x : Point)
    (f : C(Point,ℂ)) : ‖commFun δ a e f x‖ ≤
      |a| * δ^2 * (∫ u, ‖f (neighbor x δ u)‖ ∂direction) := by
  let y := neighbor x δ
  have hi {g : Circle → ℂ} (hg : Continuous g) : Integrable g direction :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : commFun δ a e f x =
      ∫ u, (coordFun e (y u) - coordFun e x) * (phaseFun a (y u) - phaseFun a x) * f (y u)
        ∂direction := by
    simp only [commFun,sub_apply,mul_apply,average_apply,← integral_const_mul]
    rw [← integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      ← integral_sub (hi (by fun_prop)) (hi (by fun_prop)),← integral_const_mul,
      ← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    refine integral_congr_ae (.of_forall fun u => ?_)
    unfold y
    ring
  rw [hh,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((hi (by unfold y; fun_prop)).norm)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) ?_)
  intro u
  have hc : ‖coordFun e (y u) - coordFun e x‖ ≤ δ := by
    simp only [coordFun,ContinuousMap.coe_mk,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact coord_neighbor hd e x u
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hc (phase_neighbor hd a x u)
    (norm_nonneg _) hd.le).trans_eq (by ring)) (norm_nonneg _)

theorem difference_phase_comm {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (a : ℝ) (e : Point) :
    ‖difference δ e * phase a - phase a * difference δ e‖ ≤ |a| * δ^2 := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    have hφ (g : C(Point,ℂ)) : transformC (phaseFun a * g) = phase a (transformC g) := by
      rw [← phase_matrix]; exact (Weight.matrix_ofC _ _).symm
    have hi : (difference δ e * phase a - phase a * difference δ e) (transformC f) =
        transformC (commFun δ a e f) := by
      simp only [commFun,map_sub,transformC_step hd hu,transformC_coord,hφ,
        difference,mul_apply_eq_comp,sub_apply]
    let g : C(Point,ℂ) := ⟨fun x => ↑‖f x‖, by fun_prop⟩
    have hg : ‖transformC g‖^2 = ‖transformC f‖^2 := by
      rw [transformC_norm_sq,transformC_norm_sq]
      simp [g]
    have hh : ‖transformC (average δ g)‖^2 ≤ ‖transformC f‖^2 := by
      rw [← hg,transformC_step hd hu]
      exact pow_le_pow_left₀ (norm_nonneg _) (contraction (step_norm _) _) _
    rw [hi]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    rw [transformC_norm_sq,transformC_norm_sq,← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) ?_
    filter_upwards with x
    simp only [← mul_pow,average_apply,g,ContinuousMap.coe_mk,integral_complex_ofReal,
      Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((comm_pointwise hd a e x f).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) _

theorem edge_le_left {X Y : Op} (h : ‖X‖ ≤ 1) : ‖X*Y‖ ≤ ‖Y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem edge_le_right {X Y : Op} (h : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

private theorem difference_pair {δ b C : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (hc : ‖pair δ b - step δ ^ 2‖ ≤ C * δ^2) (a : ℝ) (j : ℕ) (e : Point) :
    ‖difference δ e * (phase a * pair δ b ^ j)‖ ≤
      δ * (1 / Real.sqrt ((j:ℝ)+1) + 2 * Real.sqrt j * (C*δ^2)) +
      δ^2/2 + |a| * δ^2 := by
  let P := pair δ b ^ j
  have hp : ‖P‖ ≤ 1 := power_bound (pair_norm _ _) j
  have hc' := lossOp_pair hd hu hc j
  let R := 1 / Real.sqrt ((j:ℝ)+1) + 2 * Real.sqrt j * (C*δ^2)
  have hR : 0 ≤ R := (norm_nonneg _).trans hc'
  have h₁ : ‖difference δ e * P‖ ≤ δ*R + δ^2/2 := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    rw [mul_apply_eq_comp,add_mul,mul_assoc]
    refine (difference_bound hd hu _ _).trans (add_le_add ?_ ?_)
    · rw [← lossOp_norm_apply hd hu]
      exact mul_le_mul_of_nonneg_left ((lossOp δ * P).le_of_opNorm_le hc' v) hd.le
    · exact mul_le_mul (by linarith only [Real.one_sub_sq_div_two_le_cos (x := δ)])
        (contraction hp _) (norm_nonneg _) (by positivity)
  rw [← mul_assoc]
  have he : difference δ e * phase a * P = phase a * (difference δ e * P) +
      (difference δ e * phase a - phase a * difference δ e) * P := by
    rw [sub_mul,← mul_assoc,add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((edge_le_left (phase_norm _).le).trans h₁)
    ((edge_le_right hp).trans (difference_phase_comm hd hu a e)))

private theorem edge_scalar {N j : ℕ} (hj : N ≤ 64*j) (hj' : j ≤ N)
    {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (a : ℝ) :
    N * (δ * (1 / Real.sqrt ((j:ℝ)+1) + 2 * Real.sqrt j * (C*δ^2)) +
      δ^2/2 + |a| * δ^2) ≤ (9+2*C) * (1+N*δ^2)^2 * (1+|a|) := by
  let u := (N:ℝ)*δ^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hx : Real.sqrt N * δ ≤ 1+u := by
    have h : (Real.sqrt N * δ)^2 = u := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [h,sq_nonneg (Real.sqrt N * δ - 1),hu]
  have hj₁ : Real.sqrt N ≤ 8 * Real.sqrt ((j:ℝ)+1) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [show (N:ℝ) ≤ 64*j by exact_mod_cast hj]⟩
  have hj₂ : Real.sqrt j ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hj')
  have h₁ : (N:ℝ) * δ * (1 / Real.sqrt ((j:ℝ)+1)) ≤ 8*(1+u) := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have hp := mul_le_mul hj₁ hx (by positivity) (by positivity)
    rw [← mul_assoc,Real.mul_self_sqrt (by positivity)] at hp
    linarith
  have h₂ : Real.sqrt j * δ ≤ 1 + u :=
    (mul_le_mul_of_nonneg_right hj₂ hd.le).trans hx
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*C*u by positivity)
  have h₄ : 8*(1+u) + 2*C*u*(1+u) + u/2 + |a| *u ≤
      (9+2*C)*(1+u)^2*(1+|a|) := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine le_trans ?_ h₄
  unfold u at h₁ h₃ ⊢
  linarith only [h₁,h₃]

/-- An edge carrying the sum of the physical coordinates at its ends. -/
def edgeDiff (δ a : ℝ) (e : Point) : Op :=
  coordOp e * physicalStep (Real.pi-δ) a + physicalStep (Real.pi-δ) a * coordOp e

private theorem edgeDiff_right {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (a : ℝ) (e : Point) :
    edgeDiff δ a e = phase (2*a) * parity * difference δ e := by
  have h : fullStep (Real.pi-δ) = parity * step δ := by
    rw [← fullStep_eq_step _ ⟨hd,hu⟩,← parity_fullStep δ ⟨hd,by linarith⟩,
      ← mul_assoc,parity_involution,one_mul]
  rw [edgeDiff,physicalStep,h,← mul_assoc (coordOp e),← phase_coord,difference,mul_sub]
  simp only [mul_assoc]
  rw [← mul_assoc parity (coordOp e),parity_coord,neg_mul,mul_neg,sub_neg_eq_add,mul_assoc (coordOp e),add_comm]

private theorem edgeDiff_left {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (a : ℝ) (e : Point) :
    edgeDiff δ a e = -(phase (2*a) * difference δ e * parity) := by
  rw [edgeDiff,physicalStep,fullStep_parity δ ⟨hd,by linarith⟩,fullStep_eq_step _ ⟨hd,hu⟩,
    ← mul_assoc (coordOp e),← phase_coord,difference,mul_sub,sub_mul,neg_sub]
  simp only [mul_assoc,parity_coord,mul_neg,sub_eq_add_neg]

private theorem rev_pair {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (b : ℝ) (j : ℕ) :
    adjoint (pair δ b ^ j) = pair δ (-b) ^ j := by
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  rw [← star_eq_adjoint,star_pow,star_eq_adjoint]
  simp only [pair,hm,phase_adjoint,step_adjoint δ hd hu,neg_neg,mul_assoc]

private theorem rev_difference {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) :
    adjoint (difference δ e) = -difference δ e := by
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  rw [difference,map_sub,hm,hm,coordOp_adjoint,step_adjoint δ hd hu,neg_sub]

/-- The first or last 2j steps of a long arc smooth the adjacent
difference. The last estimate includes the possibly large field at the
start of the next arc. -/
theorem edge_smoothing (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N j : ℕ} {δ b : ℝ}, N ≤ 64*j → j ≤ N →
      0 < δ → δ ≤ Real.pi/4 → |b| ≤ B → ∀ (e : Point) (a : ℝ),
      (N:ℝ) * ‖edgeDiff δ b e * physicalStep (Real.pi-δ) b ^ (2*j)‖ ≤
        K * (1+N*δ^2)^2 * (1+|b|) ∧
      (N:ℝ) * ‖physicalStep (Real.pi-δ) b ^ (2*j) * edgeDiff δ a e‖ ≤
        K * (1+N*δ^2)^2 * (1+|b-2*a|) := by
  obtain ⟨C,hC,hc⟩ := pair_comparison_uniform B
  refine ⟨9+2*C,by positivity,?_⟩
  intro N j δ b hj hj' hd hu hb e a
  have hp : ‖parity‖ ≤ 1 := diag_norm _ _
  have H (s t : ℝ) (ht : |t| ≤ B) :
      (N:ℝ) * ‖difference δ e * (phase s * pair δ t ^ j)‖ ≤
        (9+2*C) * (1+N*δ^2)^2 * (1+|s|) :=
    (mul_le_mul_of_nonneg_left (difference_pair hd hu (hc _ _ hd hu ht) s j e)
      (Nat.cast_nonneg N)).trans (edge_scalar hj hj' hd hC s)
  rw [physical_even δ b j ⟨hd,hu⟩]
  constructor
  · rw [edgeDiff_right hd hu,mul_assoc (phase _ * parity),← mul_assoc (difference _ _)]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((edge_le_left (product_unit (phase_norm _).le hp)).trans (edge_le_right (phase_norm _).le))
      (Nat.cast_nonneg N)) (H b b hb)
  · have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
    rw [edgeDiff_left hd hu,mul_neg,norm_neg,← mul_assoc,← mul_assoc, mul_assoc _ (phase (-b)),
      ← phase_add,mul_assoc (phase b),mul_assoc (phase b)]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((edge_le_right hp).trans (edge_le_left (phase_norm _).le)) (Nat.cast_nonneg N)) ?_
    rw [← LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℂ)),hm,hm,rev_pair hd hu,
      rev_difference hd hu,phase_adjoint,show -(-b+2*a)=b-2*a by ring,neg_mul,norm_neg]
    exact H _ _ (by rwa [abs_neg])

end Pendulum.Spherical
