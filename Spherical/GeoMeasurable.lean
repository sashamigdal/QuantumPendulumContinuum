module

public import Spherical.GeoSymm

/-!
# The spherical step for bounded Borel functions

The chosen frame is a reflection with a Borel formula, including at
the pole. We can therefore iterate the angular integral for bounded
Borel weights and prove the same reversibility identity.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped RealInnerProductSpace
open MeasureTheory TangentFrame

local instance spaceMeas : MeasurableSpace Space := borel _
local instance spaceBorel : BorelSpace Space := ⟨rfl⟩

theorem neighbor_measurable (β : ℝ) :
    Measurable (fun p : Point × Circle => neighbor p.1 β p.2) := by
  have h : MeasurableEmbedding (fun x : Point => x.val) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.measurableEmbedding
  apply h.measurable_comp_iff.mp
  let v (p : Point × Circle) := north.val - p.1.val
  let w (p : Point × Circle) := (polar β p.2).val
  have hv : Continuous v := continuous_const.sub continuous_fst.subtypeVal
  have hw : Continuous w := ((polar_continuous β).comp continuous_snd).subtypeVal
  change Measurable (fun p => (Submodule.span ℝ {v p})ᗮ.reflection (w p))
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq, two_smul]
  have hm : Measurable (fun p => (⟪v p, w p⟫ / ‖v p‖ ^ 2) • v p) :=
    ((hv.inner hw).measurable.div (hv.norm.pow 2).measurable).smul hv.measurable
  exact ((hm.add hm).sub hw.measurable).neg

theorem avgFun_measurable (β : ℝ) {f : Point → ℂ} (hf : Measurable f) :
    Measurable (avgFun β f) :=
  (hf.comp (neighbor_measurable β)).stronglyMeasurable.integral_prod_right'.measurable

theorem avgFun_bound (β : ℝ) {f : Point → ℂ} {M : ℝ} (_hf : Measurable f)
    (h : ∀ x, ‖f x‖ ≤ M) (x : Point) : ‖avgFun β f x‖ ≤ M := by
  simpa only [avgFun, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := direction) (f := fun u => f (neighbor x β u))
      (Filter.Eventually.of_forall (fun u => h (neighbor x β u)))

private theorem integrable_framePair (β : ℝ) {f g : Point → ℂ}
    (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) :
    Integrable (Function.uncurry (framePair β f g)) ((rotations Space).prod direction) := by
  have hm : Measurable (Function.uncurry (framePair β f g)) :=
    (hf.comp ((act_left north).comp continuous_fst).measurable).mul
      (hg.comp (act_polar_continuous β).measurable)
  apply (integrable_const (A * B)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry, framePair, norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha north))

theorem avgFun_symmetric (β : ℝ) {f g : Point → ℂ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) :
    (∫ x, f x * avgFun β g x ∂uniform) = ∫ x, avgFun β f x * g x ∂uniform :=
  avgFun_balance β f g (hf.mul (avgFun_measurable β hg)) (hg.mul (avgFun_measurable β hf))
    (integrable_framePair β hf hg ha hb) (integrable_framePair β hg hf hb ha)

theorem avgFun_stationary (β : ℝ) {f : Point → ℂ} (hf : Measurable f)
    {A : ℝ} (ha : ∀ x, ‖f x‖ ≤ A) :
    (∫ x, avgFun β f x ∂uniform) = ∫ x, f x ∂uniform := by
  have h : ∀ x : Point, ‖(1 : ℂ)‖ ≤ (1 : ℝ) := by simp
  simpa [avgFun] using avgFun_symmetric β measurable_const hf h ha

end Pendulum.Spherical
