module

public import Spherical.Weight

/-!
# Weighted spherical walks

Each step contributes its weight at the departure point. The endpoint
kernel may depend on the starting point, which is integrated against
uniform spherical probability. The resulting integral is a bounded linear
functional of a continuous kernel, even for bounded Borel weights.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame

/-- Integrate the terminal function after the prescribed weighted steps. -/
def walkFun (β : ℝ) : List Weight → (Point → ℂ) → Point → ℂ
  | [], f => f
  | w :: L, f => fun x => w x * avgFun β (walkFun β L f) x

theorem walkFun_measurable (β : ℝ) (L : List Weight) {f : Point → ℂ} (hf : Measurable f) :
    Measurable (walkFun β L f) := by
  induction L with
  | nil => exact hf
  | cons w L ih => exact w.measurable.mul (avgFun_measurable β ih)

def walkBound : List Weight → ℝ
  | [] => 1
  | w :: L => w.bounded.choose * walkBound L

theorem walkFun_bound (β : ℝ) (L : List Weight) {f : Point → ℂ} (hf : Measurable f)
    {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) (x : Point) : ‖walkFun β L f x‖ ≤ walkBound L * M := by
  induction L generalizing x with
  | nil => simpa only [walkFun, walkBound, one_mul] using h x
  | cons w L ih =>
    rw [walkFun, norm_mul, walkBound, mul_assoc]
    exact mul_le_mul (w.bounded.choose_spec x)
      (avgFun_bound β (walkFun_measurable β L hf) ih x) (norm_nonneg _)
      ((norm_nonneg _).trans (w.bounded.choose_spec x))

theorem walkFun_bounded (β : ℝ) (L : List Weight) {f : Point → ℂ} (hf : Measurable f)
    (h : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) : ∃ M : ℝ, ∀ x, ‖walkFun β L f x‖ ≤ M := by
  obtain ⟨M, hm⟩ := h
  exact ⟨_, walkFun_bound β L hf hm⟩

theorem walkFun_const_mul (β : ℝ) (L : List Weight) (c : ℂ) (f : Point → ℂ) (x : Point) :
    walkFun β L (fun y => c * f y) x = c * walkFun β L f x := by
  induction L generalizing x with
  | nil => rfl
  | cons w L ih =>
    simp only [walkFun, avgFun, ih, integral_const_mul]
    rw [mul_left_comm]

theorem walk_integrable (β : ℝ) (L : List Weight) {f : Point → ℂ}
    (hf : Measurable f) {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) (x : Point) :
    Integrable (fun u => walkFun β L f (neighbor x β u)) direction := by
  have hm := (walkFun_measurable β L hf).comp (neighbor_continuous x β).measurable
  exact (integrable_const (walkBound L * M)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => walkFun_bound β L hf h (neighbor x β u)))

theorem walkFun_add (β : ℝ) (L : List Weight) {f g : Point → ℂ}
    (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) (x : Point) :
    walkFun β L (fun y => f y + g y) x = walkFun β L f x + walkFun β L g x := by
  induction L generalizing x with
  | nil => rfl
  | cons w L ih =>
    simp only [walkFun, avgFun, ih]
    rw [integral_add (walk_integrable β L hf ha x) (walk_integrable β L hg hb x), mul_add]

/-- Joint measurability retains the starting point as an external parameter. -/
theorem walkFun_joint (β : ℝ) (L : List Weight) {K : Point × Point → ℂ} (hK : Measurable K) :
    Measurable (fun p : Point × Point => walkFun β L (fun y => K (p.1, y)) p.2) := by
  induction L with
  | nil => exact hK
  | cons w L ih =>
    have hp : Measurable (fun p : (Point × Point) × Circle => (p.1.2, p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hx : Measurable (fun p : (Point × Point) × Circle => p.1.1) := measurable_fst.fst
    have hy := (neighbor_measurable β).comp hp
    have hm := hx.prodMk hy
    have hw : Measurable (fun p : Point × Point => w p.2) := w.measurable.comp measurable_snd
    have hi := (ih.comp hm).stronglyMeasurable.integral_prod_right' (ν := direction)
    exact hw.mul hi.measurable

/-- Pair the two endpoints with a continuous kernel. -/
def walkIntegral (β : ℝ) (L : List Weight) (K : C(Point × Point, ℂ)) : ℂ :=
  ∫ x, walkFun β L (fun y => K (x, y)) x ∂uniform

private theorem walk_diagonal_bound (β : ℝ) (L : List Weight) (K : C(Point × Point, ℂ))
    (x : Point) : ‖walkFun β L (fun y => K (x, y)) x‖ ≤ walkBound L * ‖K‖ :=
  walkFun_bound β L (K.continuous.measurable.comp measurable_prodMk_left)
    (fun y => K.norm_coe_le_norm (x, y)) x

theorem walk_diagonal_integrable (β : ℝ) (L : List Weight) (K : C(Point × Point, ℂ)) :
    Integrable (fun x => walkFun β L (fun y => K (x, y)) x) uniform := by
  have hm := (walkFun_joint β L K.continuous.measurable).comp (measurable_id.prodMk measurable_id)
  exact (integrable_const (walkBound L * ‖K‖)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (walk_diagonal_bound β L K))

def walkLinear (β : ℝ) (L : List Weight) : C(Point × Point, ℂ) →ₗ[ℂ] ℂ where
  toFun := walkIntegral β L
  map_add' K H := by
    unfold walkIntegral
    rw [← integral_add (walk_diagonal_integrable β L K) (walk_diagonal_integrable β L H)]
    apply integral_congr_ae
    filter_upwards with x
    exact walkFun_add β L (K.continuous.measurable.comp measurable_prodMk_left)
      (H.continuous.measurable.comp measurable_prodMk_left)
      (fun y => K.norm_coe_le_norm (x, y)) (fun y => H.norm_coe_le_norm (x, y)) x
  map_smul' c K := by
    simp only [walkIntegral, smul_apply, RingHom.id_apply, smul_eq_mul,
      walkFun_const_mul, integral_const_mul]

def walkCLM (β : ℝ) (L : List Weight) : C(Point × Point, ℂ) →L[ℂ] ℂ :=
  (walkLinear β L).mkContinuous (walkBound L) fun K => by
    change ‖∫ x, walkFun β L (fun y => K (x, y)) x ∂uniform‖ ≤ _
    exact (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (walk_diagonal_bound β L K))).trans (by simp)

theorem walkCLM_apply (β : ℝ) (L : List Weight) (K : C(Point × Point, ℂ)) :
    walkCLM β L K = walkIntegral β L K := rfl

theorem walk_separable (β : ℝ) (L : List Weight) (f g : C(Point, ℂ)) :
    walkCLM β L (f.comp (ContinuousMap.fst ..) * g.comp (ContinuousMap.snd ..)) =
      ∫ x, f x * walkFun β L g x ∂uniform := by
  change (∫ x, walkFun β L (fun y => f x * g y) x ∂uniform) = _
  simp only [walkFun_const_mul]

end Pendulum.Spherical
