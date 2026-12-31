module

public import Spherical.MirrorAngles
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A mean-square comparison of the two spherical walks

Use a single random orthogonal transformation to orient the whole
two-step path. The initial and final points then have the same uniform
law, for every choice of the two angular parameters. This gives the
L² comparison with no contraction or stationarity hypothesis.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.TangentFrame

open scoped RealInnerProductSpace
open MeasureTheory Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Orthogonal transformations acting on the whole path. -/
abbrev Orient (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :=
  unitary (E →L[ℝ] E)

scoped instance orientMeas : MeasurableSpace (Orient E) := borel _
scoped instance orientBorel : BorelSpace (Orient E) := ⟨rfl⟩

/-- Normalized Haar measure on the orthogonal group. -/
def rotations (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] : Measure (Orient E) := (Measure.haarMeasure ⊤).inv
deriving Measure.IsMulRightInvariant

instance : IsProbabilityMeasure (rotations E) := by
  constructor
  rw [rotations, Measure.inv_apply, Set.inv_univ]
  exact Measure.haarMeasure_self

variable (F : TangentFrame E) (δ b : ℝ) (e : E)

theorem same_marginal {x y : E} (h : ‖x‖ = ‖y‖) (f : E → ℝ) :
    (∫ g : Orient E, f (g.val y) ∂rotations E) = ∫ g : Orient E, f (g.val x) ∂rotations E := by
  let A := Submodule.reflection (Submodule.span ℝ ({x - y} : Set E))ᗮ
  let R : Orient E := Unitary.linearIsometryEquiv.symm A
  have hy : R.val x = y := Submodule.reflection_sub h
  rw [← integral_mul_right_eq_self (μ := rotations E) (fun g : Orient E => f (g.val x)) R]
  apply integral_congr_ae
  filter_upwards with g
  change f (g.val y) = f (g.val (R.val x))
  rw [hy]

private theorem sq_mean {f : Circle × Circle → ℝ} (hf : Continuous f) :
    (∫ t, f t ∂angles)^2 ≤ ∫ t, (f t)^2 ∂angles := by
  let a := ∫ t, f t ∂angles
  have hm : (∫ t, 2 * a * f t - a^2 ∂angles) ≤ ∫ t, (f t)^2 ∂angles := by
    apply integral_mono
      ((continuous_const.mul hf |>.sub continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    intro t
    dsimp
    nlinarith [sq_nonneg (f t - a)]
  rw [integral_sub ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at hm
  change 2 * a * a - a^2 ≤ _ at hm
  change a^2 ≤ _
  linarith

/-- The difference of the gauged and free walks in a frame rotated by g. -/
def defect (ψ : E → ℂ) (g : Orient E) : ℂ :=
  ∫ t, (pathPhase b e (g.val F.x) (g.val (F.mid δ t.2)) (g.val (F.arrival δ t.2 t.1)) - 1) *
    ψ (g.val (F.arrival δ t.2 t.1)) ∂angles

omit [FiniteDimensional ℝ E] in
theorem defect_eq (ψ : E → ℂ) (hψ : Continuous ψ) (g : Orient E) :
    F.defect δ b e ψ g =
      F.weighted δ b ((g⁻¹).val e) (fun z => ψ (g.val z)) -
        F.free δ (fun z => ψ (g.val z)) := by
  have hi (v : E) : ⟪e, g.val v⟫ = ⟪(g⁻¹).val e, v⟫ := by
    rw [← Unitary.inner_map_map g ((g⁻¹).val e) v]
    have hcancel : g.val ((g⁻¹).val e) = e := by
      change (g * g⁻¹).val e = e
      rw [mul_inv_cancel]
      rfl
    rw [hcancel]
  have h1 : Continuous (fun t : Circle × Circle =>
      pathPhase b ((g⁻¹).val e) F.x (F.mid δ t.2) (F.arrival δ t.2 t.1)) := by
    have ha := F.arrival_cont δ
    have hm := F.mid_cont δ
    unfold pathPhase
    fun_prop
  have h2 : Continuous (fun t : Circle × Circle => ψ (g.val (F.arrival δ t.2 t.1))) :=
    hψ.comp (g.val.continuous.comp (F.arrival_cont δ))
  have h3 : Continuous (fun t : Circle × Circle =>
      pathPhase b ((g⁻¹).val e) F.x (F.mid δ t.2) (F.arrival δ t.2 t.1) *
      ψ (g.val (F.arrival δ t.2 t.1))) := h1.mul h2
  rw [weighted, free, ← integral_sub
      (h3.integrable_of_hasCompactSupport (.of_compactSpace _))
      (h2.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with t
  rw [pathPhase, pathPhase, ← map_add, hi, hi, sub_one_mul]

theorem defect_cont {ψ : E → ℂ} (hψ : Continuous ψ) : Continuous (F.defect δ b e ψ) := by
  let f := fun (g : Orient E) (t : Circle × Circle) =>
    (pathPhase b e (g.val F.x) (g.val (F.mid δ t.2)) (g.val (F.arrival δ t.2 t.1)) - 1) *
      ψ (g.val (F.arrival δ t.2 t.1))
  have hf : Continuous (Function.uncurry f) := by
    have ha := (F.arrival_cont δ).comp (continuous_snd (X := Orient E))
    have hm := (F.mid_cont δ).comp (continuous_snd (X := Orient E))
    unfold Function.uncurry f pathPhase
    fun_prop
  have hs := continuous_parametric_integral_of_continuous (μ := angles) hf isCompact_univ
  rw [Measure.restrict_univ] at hs
  exact hs


/-- Mean-square estimate with the same constant as the pointwise comparison. -/
theorem defect_l2_sq (hd : 0 ≤ δ) (hp : δ ≤ π / 4) (he : ‖e‖ = 1)
    {ψ : E → ℂ} (hψ : Continuous ψ) :
    (∫ g, ‖F.defect δ b e ψ g‖^2 ∂rotations E) ≤
      comparisonCoeff b δ ^ 2 * ∫ g : Orient E, ‖ψ (g.val F.x)‖^2 ∂rotations E := by
  let j := fun (g : Orient E) (t : Circle × Circle) => ‖ψ (g.val (F.arrival δ t.2 t.1))‖^2
  have hj : Continuous (Function.uncurry j) := by
    have ha := (F.arrival_cont δ).comp (continuous_snd (X := Orient E))
    unfold Function.uncurry j
    fun_prop
  have hji : Integrable (Function.uncurry j) ((rotations E).prod angles) :=
    hj.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : (∫ g, ∫ t, j g t ∂angles ∂rotations E) =
      ∫ g : Orient E, ‖ψ (g.val F.x)‖^2 ∂rotations E := by
    rw [integral_integral_swap hji]
    have hm (t : Circle × Circle) : (∫ g, j g t ∂rotations E) =
        ∫ g : Orient E, ‖ψ (g.val F.x)‖^2 ∂rotations E :=
      same_marginal (F.unit.trans (F.is_path δ t.2 t.1).last.symm) (fun z => ‖ψ z‖^2)
    simp_rw [hm]
    rw [integral_const, probReal_univ, one_smul]
  rw [← hs, ← integral_const_mul]
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun g => sq_nonneg _)
    (hji.integral_prod_left.const_mul _)
  filter_upwards with g
  have hψg : Continuous (fun z => ψ (g.val z)) := hψ.comp g.val.continuous
  have hpt := F.weighted_sub_free δ hd hp b ((Unitary.norm_map g⁻¹ e).trans he) hψg
  rw [← F.defect_eq δ b e ψ hψ g] at hpt
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hpt)).mpr hpt
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (sq_mean ((hψg.comp (F.arrival_cont δ)).norm)) (sq_nonneg _))

omit [FiniteDimensional ℝ E] in
private theorem continuous_integrand (ψ : BoundedContinuousFunction E ℂ) (g : Orient E) :
    Continuous (fun t : Circle × Circle =>
      (pathPhase b e (g.val F.x) (g.val (F.mid δ t.2)) (g.val (F.arrival δ t.2 t.1)) - 1) *
        ψ (g.val (F.arrival δ t.2 t.1))) := by
  have ha := F.arrival_cont δ
  have hm := F.mid_cont δ
  have hψ := ψ.continuous
  unfold pathPhase
  fun_prop

/-- The difference acting on bounded continuous functions, before completion. -/
def continuousDefect : (BoundedContinuousFunction E ℂ) →ₗ[ℂ] C(Orient E, ℂ) where
  toFun ψ := ⟨F.defect δ b e ψ, F.defect_cont δ b e ψ.continuous⟩
  map_add' ψ φ := by
    apply ContinuousMap.ext
    intro g
    change F.defect δ b e (fun z => ψ z + φ z) g = F.defect δ b e ψ g + F.defect δ b e φ g
    unfold defect
    simp only [mul_add]
    exact integral_add
      ((F.continuous_integrand δ b e ψ g).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((F.continuous_integrand δ b e φ g).integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' c ψ := by
    apply ContinuousMap.ext
    intro g
    change F.defect δ b e (fun z => c • ψ z) g = c • F.defect δ b e ψ g
    unfold defect
    simp only [mul_smul_comm, integral_smul]

variable [MeasurableSpace E] [BorelSpace E]

/-- The law of the initial point is normalized surface measure, expressed
as the image of normalized Haar measure under evaluation at a unit vector. -/
def sphereLaw : Measure E := (rotations E).map fun g : Orient E => g.val F.x

instance sphere_prob : IsProbabilityMeasure F.sphereLaw := by
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr (by infer_instance)
  exact (show Continuous (fun g : Orient E => g.val F.x) by fun_prop).aemeasurable

private theorem Lp_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) (f : X → ℂ) (hv : v =ᵐ[μ] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by simp) (Lp.aestronglyMeasurable v)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

/-- Realization of a test function in L² of the sphere. -/
def sample : (BoundedContinuousFunction E ℂ) →ₗ[ℂ] Lp ℂ 2 F.sphereLaw :=
  (BoundedContinuousFunction.toLp 2 F.sphereLaw ℂ).toLinearMap

theorem sample_dense : DenseRange F.sample :=
  BoundedContinuousFunction.toLp_denseRange ℂ F.sphereLaw ℂ (by simp)

/-- Difference of the two walks on test functions with the orientation
variable viewed as a point of the orthogonal group. -/
def testDefect : (BoundedContinuousFunction E ℂ) →ₗ[ℂ] Lp ℂ 2 (rotations E) :=
  (ContinuousMap.toLp 2 (rotations E) ℂ).toLinearMap.comp (F.continuousDefect δ b e)

theorem testDefect_bound (hd : 0 ≤ δ) (hp : δ ≤ π / 4) (he : ‖e‖ = 1)
    (ψ : BoundedContinuousFunction E ℂ) :
    ‖F.testDefect δ b e ψ‖ ≤ comparisonCoeff b δ * ‖F.sample ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (comparisonCoeff_nonneg _ _) (norm_nonneg _))).mp
  have hi : F.sample ψ =ᵐ[F.sphereLaw] ψ :=
    BoundedContinuousFunction.coeFn_toLp 2 F.sphereLaw ℂ ψ
  have ho : F.testDefect δ b e ψ =ᵐ[rotations E] F.defect δ b e ψ :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (rotations E) (F.continuousDefect δ b e ψ)
  rw [Lp_norm_sq _ _ ho, mul_pow, Lp_norm_sq _ _ hi, sphereLaw, integral_map]
  · exact F.defect_l2_sq δ b e hd hp he ψ.continuous
  · exact (show Continuous (fun g : Orient E => g.val F.x) by fun_prop).aemeasurable
  · exact (ψ.continuous.norm.pow 2).aestronglyMeasurable

/-- The L² extension of the two-step difference, with the result represented
on the orthogonal frames over the sphere. -/
def pairDefect : Lp ℂ 2 F.sphereLaw →L[ℂ] Lp ℂ 2 (rotations E) :=
  (F.testDefect δ b e).extendOfNorm F.sample

/-- On bounded continuous inputs the extension agrees almost everywhere
with the angular integral that defines the two-step difference. -/
theorem pairDefect_eq (hd : 0 ≤ δ) (hp : δ ≤ π / 4) (he : ‖e‖ = 1)
    (ψ : BoundedContinuousFunction E ℂ) :
    F.pairDefect δ b e (F.sample ψ) =ᵐ[rotations E] F.defect δ b e ψ := by
  rw [pairDefect, LinearMap.extendOfNorm_eq F.sample_dense
    ⟨_, F.testDefect_bound δ b e hd hp he⟩]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (rotations E) (F.continuousDefect δ b e ψ)

/-- Operator norm version of §S38.8(a) on the whole L² domain. -/
theorem pairDefect_bound (hd : 0 ≤ δ) (hp : δ ≤ π / 4) (he : ‖e‖ = 1) :
    ‖F.pairDefect δ b e‖ ≤ (|b| + b^2 / 2) * δ^2 :=
  LinearMap.opNorm_extendOfNorm_le F.sample_dense (comparisonCoeff_nonneg b δ)
    (F.testDefect_bound δ b e hd hp he)

end Pendulum.Spherical.TangentFrame
