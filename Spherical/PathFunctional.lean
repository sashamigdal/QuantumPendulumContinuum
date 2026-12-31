module

public import Spherical.PathSpace

/-!
# Continuous observables at positive return time

The N directions entering the observable may be coupled arbitrarily.
The only estimate needed for passage to the closure limit is domination
by the total return mass times the uniform norm of the observable.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame

private abbrev Paths := ℕ → Point
private abbrev Test := C(Paths,ℂ)

private def tailTest (F : Test) (x : Point) : Test :=
  ⟨fun X => F (pathCons x X), F.continuous.comp (continuous_pi fun i => by
    cases i
    · exact continuous_const
    · exact continuous_apply _)⟩

private lemma path_bound (β : ℝ) (n : ℕ) (F : Test) (x : Point) :
    ‖pathIntegral β n x F‖ ≤ ‖F‖ := by
  suffices ∀ (f : Paths → ℂ), (∀ X, ‖f X‖ ≤ ‖F‖) → ∀ y, ‖pathIntegral β n y f‖ ≤ ‖F‖ from
    this F F.norm_coe_le_norm x
  induction n with
  | zero => exact fun f h y => h _
  | succ n ih =>
    intro f hf y
    rw [pathIntegral]
    simpa using norm_integral_le_of_norm_le_const (μ := direction)
      (f := fun u => pathIntegral β n (neighbor y β u) (fun X => f (pathCons y X)))
      (.of_forall fun u => ih _ (fun X => hf (pathCons y X)) (neighbor y β u))

private lemma path_int {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (β : ℝ) (n : ℕ) (F : Test) (x : A → Point) (hx : Measurable x) :
    Integrable (fun a => pathIntegral β n (x a) F) μ :=
  Integrable.of_bound ((pathIntegral_measurable β n F.continuous.measurable).comp hx).aestronglyMeasurable
    ‖F‖ (.of_forall fun _ => path_bound β n F _)

private lemma path_add (β : ℝ) (n : ℕ) (x : Point) (F G : Test) :
    pathIntegral β n x (F+G : Test) = pathIntegral β n x F + pathIntegral β n x G := by
  induction n generalizing F G x with
  | zero => rfl
  | succ n ih =>
    rw [pathIntegral, pathIntegral, pathIntegral]
    refine Eq.trans ?_ (integral_add
      (path_int direction β n (tailTest F x) _ (neighbor_continuous x β).measurable)
      (path_int direction β n (tailTest G x) _ (neighbor_continuous x β).measurable))
    exact integral_congr_ae (.of_forall fun _ => ih _ (tailTest F x) (tailTest G x))

private lemma dom_int {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℂ} (hg : Integrable g μ) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c * (g x).re) :
    ‖∫ x, f x ∂μ‖ ≤ c * (∫ x, g x ∂μ).re := by
  rw [show Complex.re = RCLike.re (K := ℂ) from rfl, ← integral_re hg, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.re.const_mul c) (.of_forall h)

private lemma path_dom (β : ℝ) (n : ℕ) (F G : Test) (c : ℝ)
    (h : ∀ X, ‖F X‖ ≤ c * (G X).re) (x : Point) :
    ‖pathIntegral β n x F‖ ≤ c * (pathIntegral β n x G).re := by
  induction n generalizing F G x with
  | zero => exact h _
  | succ n ih =>
    rw [pathIntegral, pathIntegral]
    apply dom_int (path_int direction β n (tailTest G x) _ (neighbor_continuous x β).measurable)
    exact fun _ => ih (tailTest F x) (tailTest G x) (fun _ => h _) _

private lemma im_int {A : Type} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (hi : Integrable f μ) (h : ∀ x, (f x).im = 0) : (∫ x, f x ∂μ).im = 0 := by
  rw [show Complex.im = RCLike.im (K := ℂ) from rfl, ← integral_im hi]
  exact integral_eq_zero_of_ae (.of_forall h)

private lemma path_real (β : ℝ) (n : ℕ) (F : Test)
    (h : ∀ X, (F X).im = 0) (x : Point) : (pathIntegral β n x F).im = 0 := by
  induction n generalizing F x with
  | zero => exact h _
  | succ n ih =>
    rw [pathIntegral]
    exact im_int (path_int direction β n (tailTest F x) _ (neighbor_continuous x β).measurable)
      (fun _ => ih (tailTest F x) (fun _ => h _) _)

def returnTest (N : ℕ) (s : ℝ) (F : C(Polygon N,ℂ)) : C(ℕ → Point,ℂ) :=
  ⟨fun X => F (prefixPath N X) * returnKernel s (X 0, X N), by fun_prop⟩

def regularLinear (β : ℝ) (N : ℕ) (s : ℝ) : C(Polygon N,ℂ) →ₗ[ℂ] ℂ where
  toFun F := pathExpectation β N (returnTest N s F)
  map_add' F G := by
    have e : returnTest N s (F+G) = returnTest N s F + returnTest N s G := by
      ext X : 1
      simp [returnTest, add_mul]
    rw [e, pathExpectation, pathExpectation, pathExpectation]
    refine Eq.trans ?_ (integral_add
      (path_int uniform β N (returnTest N s F) id measurable_id)
      (path_int uniform β N (returnTest N s G) id measurable_id))
    exact integral_congr_ae (.of_forall fun _ => path_add β N _ _ _)
  map_smul' a F := by
    change pathExpectation β N _ = a * pathExpectation β N _
    have e : ⇑(returnTest N s (a • F)) = fun X => a * returnTest N s F X := by
      funext X
      simp [returnTest, mul_assoc]
    rw [pathExpectation, pathExpectation, e, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => pathIntegral_const_mul _ _ _ _ _)

def regularPath (β : ℝ) (N : ℕ) (s : ℝ) : C(Polygon N,ℂ) →L[ℂ] ℂ :=
  (regularLinear β N s).mkContinuous ‖returnKernel s‖ <| by
    intro F
    have h : ‖returnTest N s F‖ ≤ ‖returnKernel s‖ * ‖F‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro X
      rw [returnTest, ContinuousMap.coe_mk, norm_mul, mul_comm]
      exact mul_le_mul ((returnKernel s).norm_coe_le_norm _) (F.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
    exact (show ‖pathExpectation β N (returnTest N s F)‖ ≤ ‖returnTest N s F‖ by
      simpa [pathExpectation] using norm_integral_le_of_norm_le_const (μ := uniform)
        (f := fun x => pathIntegral β N x (returnTest N s F))
        (.of_forall (path_bound β N (returnTest N s F)))).trans h

theorem regularPath_apply (β : ℝ) (N : ℕ) (s : ℝ) (F : C(Polygon N,ℂ)) :
    regularPath β N s F = pathExpectation β N (fun X =>
      F (prefixPath N X) * returnKernel s (X 0, X N)) := rfl

theorem regularPath_bound (β : ℝ) (N : ℕ) (s : ℝ) (hs : 0 < s) (F : C(Polygon N,ℂ)) :
    ‖regularPath β N s F‖ ≤ ‖F‖ * (regularPath β N s 1).re := by
  change ‖pathExpectation β N (returnTest N s F)‖ ≤ ‖F‖ * (pathExpectation β N (returnTest N s 1)).re
  apply dom_int (path_int uniform β N (returnTest N s 1) id measurable_id)
  apply path_dom
  intro X
  simp only [returnTest, ContinuousMap.coe_mk, one_apply, one_mul, norm_mul]
  rw [← returnKernel_norm s hs]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _)

theorem regularPath_pos (β : ℝ) (N : ℕ) (s : ℝ) (hs : 0 < s) (F : C(Polygon N,ℂ))
    (hF : ∀ x, 0 ≤ (F x).re) : 0 ≤ (regularPath β N s F).re := by
  have hh (X : Paths) : ‖(0 : Test) X‖ ≤ 1 * (returnTest N s F X).re := by
    simp only [returnTest, ContinuousMap.coe_mk, zero_apply, norm_zero, one_mul, Complex.mul_re,
      returnKernel_im s hs, mul_zero, sub_zero]
    exact mul_nonneg (hF _) (returnKernel_nonneg s hs _ _)
  have h := dom_int (path_int uniform β N (returnTest N s F) id measurable_id)
    (path_dom β N 0 _ 1 hh)
  rw [one_mul] at h
  exact (norm_nonneg _).trans h

theorem regularPath_real (β : ℝ) (N : ℕ) (s : ℝ) (hs : 0 < s) (F : C(Polygon N,ℂ))
    (hF : ∀ x, (F x).im = 0) : (regularPath β N s F).im = 0 := by
  apply im_int (path_int uniform β N (returnTest N s F) id measurable_id)
  apply path_real
  intro X
  simp [returnTest, Complex.mul_im, returnKernel_im s hs, hF]

theorem regularPath_rotate (β : ℝ) (N : ℕ) (s : ℝ) (hs : 0 < s) (F : C(Polygon N,ℂ))
    (g : Frame) : regularPath β N s (F.comp (rotatePath N g)) = regularPath β N s F := by
  change _ = pathExpectation β N (returnTest N s F)
  rw [← pathExpectation_act β N g (returnTest N s F).continuous.measurable, regularPath_apply]
  congr 1
  funext X
  simp only [returnTest, ContinuousMap.coe_mk, returnKernel_act s hs]
  rfl

end Pendulum.Spherical
