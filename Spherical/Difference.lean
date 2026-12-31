module

public import Spherical.AverageL2
public import Spherical.PhaseFunction
public import Spherical.Commutator

/-!
# A single edge difference

The component of a neighbouring point in a unit direction is its
conditional mean plus a centred term of magnitude at most sin δ.
Cauchy–Schwarz bounds its covariance with the transported function by
the conditional standard deviation. Stationarity then identifies the
integrated variance with the exact energy loss in one free step.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped RealInnerProductSpace ComplexConjugate

def coordFun (e : Point) : C(Point,ℂ) := ⟨fun x => ↑⟪e.val,x.val⟫, by fun_prop⟩

def coordOp (e : Point) : Op := (Weight.ofC (coordFun e)).matrix

/-- The step carrying the increment of the coordinate along e. -/
def difference (δ : ℝ) (e : Point) := step δ * coordOp e - coordOp e * step δ

/-- The energy seminorm, written as the square root of the loss. -/
def stepLoss (δ : ℝ) (v : Modes) := Real.sqrt (‖v‖^2 - ‖step δ v‖^2)

private theorem integrable_circ {E : Type} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f direction :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem centered_sq {f : Circle → ℂ} (hf : Continuous f) :
    (∫ u, ‖f u - ∫ v, f v ∂direction‖^2 ∂direction) =
      (∫ u, ‖f u‖^2 ∂direction) - ‖∫ v, f v ∂direction‖^2 := by
  let a := ∫ v, f v ∂direction
  have hi : Continuous (fun u => (2:ℝ) * ⟪a,f u⟫) := by fun_prop
  have hs : Integrable (fun u => ‖f u‖^2) direction := integrable_circ (hf.norm.pow 2)
  have h := integrable_circ hi
  change (∫ u, ‖f u - a‖^2 ∂direction) = _
  simp_rw [norm_sub_sq_real, real_inner_comm a _]
  rw [integral_add (hs.sub' h) (integrable_const _), integral_sub hs h, integral_const_mul,
    integral_inner (𝕜 := ℝ) (integrable_circ hf), integral_const, probReal_univ, one_smul]
  change _ - 2 * ⟪a,a⟫ + _ = _
  rw [real_inner_self_eq_norm_sq]
  unfold a
  ring

private theorem mean_sq {f : Circle → ℂ} (hf : Continuous f) :
    ‖∫ v, f v ∂direction‖^2 ≤ ∫ u, ‖f u‖^2 ∂direction :=
  sub_nonneg.mp ((integral_nonneg (fun _ => sq_nonneg _)).trans_eq (centered_sq hf))

private theorem tangent_mean (x e : Point) :
    (∫ u : Circle, ⟪e.val,(frame x).val (tangent u)⟫ ∂direction) = 0 := by
  let g := fun u : Circle => ⟪e.val,(frame x).val (tangent u)⟫
  have h := integral_mul_left_eq_self (μ := direction) g (-1)
  have hneg (u : Circle) : g (-1 * u) = -g u := by
    have ht : tangent (↑((-1 : Circle) * u) : ℂ) = -tangent u := by
      simp [tangent, add_comm]
    simp only [g, ht, map_neg, inner_neg_right]
  simp_rw [hneg, integral_neg] at h
  change (∫ u, g u ∂direction) = 0
  linarith

private theorem coord_mean (δ : ℝ) (e x : Point) :
    (∫ u, coordFun e (neighbor x δ u) ∂direction) = (Real.cos δ : ℂ) * coordFun e x := by
  change (∫ u, (↑⟪e.val,(neighbor x δ u).val⟫ : ℂ) ∂direction) =
    (Real.cos δ : ℂ) * ↑⟪e.val,x.val⟫
  rw [integral_complex_ofReal, ← Complex.ofReal_mul]
  simp_rw [neighbor_val, inner_add_right, real_inner_smul_right]
  rw [integral_add (integrable_const _) (integrable_circ (by fun_prop)), integral_const,
    probReal_univ, one_smul, integral_const_mul, tangent_mean, mul_zero, add_zero]

theorem coordFun_bound (e x : Point) : ‖coordFun e x‖ ≤ 1 := by
  change ‖(↑⟪e.val,x.val⟫ : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  simpa only [point_norm,one_mul] using abs_real_inner_le_norm e.val x.val

private theorem coord_fluctuation {δ : ℝ} (hd : 0 < δ) (e x : Point) (u : Circle) :
    ‖coordFun e (neighbor x δ u) - (Real.cos δ : ℂ) * coordFun e x‖ ≤ δ := by
  change ‖(↑⟪e.val,(neighbor x δ u).val⟫ : ℂ) - _ * ↑⟪e.val,x.val⟫‖ ≤ δ
  rw [neighbor_val, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, add_sub_cancel_left,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h := abs_real_inner_le_norm e.val ((frame x).val (tangent u))
  rw [point_norm, Unitary.norm_map, tangent_norm, Circle.norm_coe, one_mul] at h
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
    (Real.abs_sin_le_abs.trans_eq (abs_of_pos hd))

private theorem covariance_bound {f g : Circle → ℂ} {a : ℂ} {δ : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hmean : (∫ u, g u ∂direction) = a)
    (hbound : ∀ u, ‖g u - a‖ ≤ δ) :
    ‖(∫ u, g u * f u ∂direction) - a * ∫ u, f u ∂direction‖^2 ≤
      δ^2 * ((∫ u, ‖f u‖^2 ∂direction) - ‖∫ u, f u ∂direction‖^2) := by
  let b := ∫ u, f u ∂direction
  have hc : Continuous (fun u => g u - a) := by fun_prop
  have he : (∫ u, (g u - a) * (f u - b) ∂direction) =
      (∫ u, g u * f u ∂direction) - a * b := by
    simp_rw [mul_sub (g _ - a)]
    erw [integral_sub (integrable_circ (hc.mul hf)) (integrable_circ (hc.mul (continuous_const (y := b)))),
      integral_mul_const, integral_sub (integrable_circ hg) (integrable_const _),
      integral_const, probReal_univ, one_smul, hmean, sub_self, zero_mul, sub_zero]
    change (∫ u, (g u - a)*f u ∂direction) = _
    simp_rw [sub_mul]
    erw [integral_sub (integrable_circ (hg.mul hf)) ((integrable_circ hf).const_mul _),
      integral_const_mul]
    rfl
  have h : Continuous (fun u => (g u - a) * (f u - b)) := by fun_prop
  rw [← centered_sq hf, ← integral_const_mul (δ^2)]
  change ‖_ - a*b‖^2 ≤ _
  rw [← he]
  refine (mean_sq h).trans (integral_mono (integrable_circ (h.norm.pow _))
    (integrable_circ (by fun_prop)) ?_)
  intro u
  dsimp
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound u) _) (sq_nonneg _)

theorem transformC_norm_sq (f : C(Point,ℂ)) :
    ‖transformC f‖^2 = ∫ x, ‖f x‖^2 ∂uniform := by
  change ‖fourier (includeC f)‖^2 = _
  rw [LinearIsometryEquiv.norm_map, norm_sq_eq_re_inner (𝕜 := ℂ),includeC_inner,
    ← integral_re (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

private theorem coord_covariance {δ : ℝ} (hd : 0 < δ) (e : Point) (f : C(Point,ℂ)) :
    ‖transformC (average δ (coordFun e * f) - (Real.cos δ : ℂ) • (coordFun e * average δ f))‖^2 ≤
      δ^2 * (‖transformC f‖^2 - ‖transformC (average δ f)‖^2) := by
  have hi : Integrable (fun x => ‖f x‖^2) uniform :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun p : Point × Circle => ‖f (neighbor p.1 δ p.2)‖^2) (uniform.prod direction) :=
    ((neighbor_preserving δ).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h : (∫ x, ‖f x‖^2 ∂uniform) =
      ∫ x, ∫ u, ‖f (neighbor x δ u)‖^2 ∂direction ∂uniform := by
    conv_lhs => rw [← (neighbor_preserving δ).map_eq]
    erw [integral_map (neighbor_measurable δ).aemeasurable (by rw [(neighbor_preserving δ).map_eq]; exact hi.aestronglyMeasurable), integral_prod _ hj]
  erw [transformC_norm_sq,transformC_norm_sq,transformC_norm_sq,h,
    ← integral_sub hj.integral_prod_left
      (((average δ f).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hj.integral_prod_left.sub' (((average δ f).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))).const_mul _)
  filter_upwards with x
  simp only [sub_apply, smul_apply, mul_apply,
    smul_eq_mul, ← mul_assoc]
  exact covariance_bound (f.continuous.comp (neighbor_continuous x δ))
    ((coordFun e).continuous.comp (neighbor_continuous x δ)) (coord_mean δ e x)
    (coord_fluctuation hd e x)

theorem coordOp_norm (e : Point) : ‖coordOp e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih g =>
    change ‖(Weight.ofC (coordFun e)).matrix (fourier (includeC g))‖ ≤ _
    rw [Weight.matrix_ofC]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖transformC _‖^2 ≤ _
    rw [transformC_norm_sq,transformC_norm_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((g.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    filter_upwards with x
    rw [mul_apply, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (coordFun_bound e x)) _

theorem stepLoss_sq (δ : ℝ) (v : Modes) : stepLoss δ v ^ 2 = ‖v‖^2 - ‖step δ v‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (contraction (step_norm _) v) _))

theorem transformC_step {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (f : C(Point,ℂ)) :
    transformC (average δ f) = step δ (transformC f) := by
  rw [← fullStep_eq_step _ ⟨hd,hu⟩]
  exact fourier_average _ ⟨hd,by linarith⟩ _

theorem transformC_coord (e : Point) (f : C(Point,ℂ)) :
    transformC (coordFun e * f) = coordOp e (transformC f) := (Weight.matrix_ofC _ _).symm

/-- The conditional variance bound on all of L², for any unit direction. -/
theorem difference_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (e : Point) (v : Modes) :
    ‖difference δ e v‖ ≤ δ * stepLoss δ v + (1-Real.cos δ) * ‖v‖ := by
  have h : ‖step δ (coordOp e v) - (Real.cos δ : ℂ) • coordOp e (step δ v)‖ ≤
      δ * stepLoss δ v := by
    induction v using transformC_dense.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by unfold stepLoss; fun_prop)
    | ih g =>
      apply le_of_sq_le_sq _ (mul_nonneg hd.le (Real.sqrt_nonneg _))
      erw [mul_pow,stepLoss_sq]
      have hb := coord_covariance hd e g
      rw [map_sub, map_smul, transformC_step hd hu, transformC_coord, transformC_coord,
        transformC_step hd hu] at hb
      exact hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ?_)
  have ht : (Real.cos δ : ℂ) • coordOp e (step δ v) - (coordOp e * step δ) v =
      ((Real.cos δ : ℂ) - 1) • coordOp e (step δ v) := by rw [sub_smul, one_smul]; rfl
  erw [ht, norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.cos_le_one δ))]
  exact mul_le_mul_of_nonneg_left
    ((contraction (coordOp_norm e) _).trans (contraction (step_norm _) _))
    (sub_nonneg.mpr (Real.cos_le_one δ))

end Pendulum.Spherical
