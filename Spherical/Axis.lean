module

public import Spherical.Path
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Independence of the direction of the midpoint observable

Applying one orthogonal transformation to every point of a path
preserves the path expectation. It also preserves the positive-time
return kernel, so any unit vector can serve as the projection axis.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame Finset
open scoped RealInnerProductSpace

theorem act_preserving (g : Frame) : MeasurePreserving (act g) uniform uniform := by
  refine ⟨(act_right g).measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  rw [integral_map (act_right g).aemeasurable f.continuous.aestronglyMeasurable]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact uniform_act g (fun x => (f x : ℂ)) f.continuous.ofReal

private theorem joint_path_measurable (β : ℝ) (N : ℕ) {A : Type} [MeasurableSpace A]
    {x : A → Point} (hx : Measurable x)
    {F : A × (ℕ → Point) → ℂ} (hF : Measurable F) :
    Measurable (fun a => pathIntegral β N (x a) (fun X => F (a, X))) := by
  induction N generalizing A with
  | zero =>
    have hm : Measurable (fun a : A => (fun _ : ℕ => x a)) := Measurable.of_eval fun _ => hx
    exact hF.comp (measurable_id.prodMk hm)
  | succ n ih =>
    have hh : Measurable (fun p : (A × Circle) × (ℕ → Point) => pathCons (x p.1.1) p.2) := by
      apply Measurable.of_eval
      intro k
      cases k with
      | zero => exact hx.comp measurable_fst.fst
      | succ j => exact measurable_snd.eval (a := j)
    have hg := hF.comp (measurable_fst.fst.prodMk hh)
    have ht : Measurable (fun p : A × Circle => (x p.1, p.2)) :=
      (hx.comp measurable_fst).prodMk measurable_snd
    have hr := ih ((neighbor_measurable β).comp ht) hg
    exact (hr.stronglyMeasurable.integral_prod_right' (ν := direction)).measurable

theorem pathIntegral_measurable (β : ℝ) (N : ℕ) {F : (ℕ → Point) → ℂ} (hF : Measurable F) :
    Measurable (fun x => pathIntegral β N x F) :=
  joint_path_measurable β N measurable_id (hF.comp measurable_snd)

private theorem pathCons_act (g : Frame) (x : Point) (X : ℕ → Point) :
    (fun k => act g (pathCons x X k)) = pathCons (act g x) (fun k => act g (X k)) := by
  funext k
  cases k <;> rfl

theorem pathIntegral_act (β : ℝ) (N : ℕ) (g : Frame) (x : Point) (F : (ℕ → Point) → ℂ) :
    pathIntegral β N x (fun X => F (fun k => act g (X k))) = pathIntegral β N (act g x) F := by
  induction N generalizing x F with
  | zero => rfl
  | succ n ih =>
    let H := fun y => pathIntegral β n y (fun X => F (pathCons (act g x) X))
    change _ = avgFun β H (act g x)
    rw [pathIntegral, avgFun_act]
    apply integral_congr_ae
    filter_upwards with u
    simp only [pathCons_act]
    exact ih _ (fun X => F (pathCons (act g x) X))

theorem pathExpectation_act (β : ℝ) (N : ℕ) (g : Frame)
    {F : (ℕ → Point) → ℂ} (hF : Measurable F) :
    pathExpectation β N (fun X => F (fun k => act g (X k))) = pathExpectation β N F := by
  unfold pathExpectation
  simp_rw [pathIntegral_act]
  rw [← integral_map (act_right g).aemeasurable (pathIntegral_measurable β N hF).aestronglyMeasurable,
    (act_preserving g).map_eq]

theorem returnKernel_act (s : ℝ) (hs : 0 < s) (g : Frame) (x y : Point) :
    returnKernel s (act g x, act g y) = returnKernel s (x, y) := by
  rw [returnKernel_apply s hs, returnKernel_apply s hs, act_val, act_val, Unitary.inner_map_map]

def axisMidpointHeight (β : ℝ) (e : Point) (X : ℕ → Point) (k : ℕ) : ℝ :=
  polygonRadius β * (⟪e.val, (X k).val⟫ + ⟪e.val, (X (k+1)).val⟫) / 2

def axisMidpointQ (N m : ℕ) (β : ℝ) (e : Point) (X : ℕ → Point) : ℝ :=
  (∑ k ∈ range m, axisMidpointHeight β e X k) / m -
    (∑ k ∈ range (N-m), axisMidpointHeight β e X (m+k)) / (↑(N-m) : ℝ)

def axisExpectation (N m : ℕ) (β h s : ℝ) (e : Point) : ℂ :=
  pathExpectation β N (fun X =>
    Complex.exp (Complex.I * ↑(h * N * axisMidpointQ N m β e (closePath N X))) *
      returnKernel s (X 0, X N))

theorem height_frame (e x : Point) : height (act (frame e) x) = ⟪e.val, x.val⟫ := by
  have he : (frame e).val e.val = north.val := congrArg Subtype.val (swapFrame_right north e)
  rw [← Unitary.inner_map_map (frame e) e.val x.val, he]
  exact (axis_inner 0 _).symm

theorem midpointExpectation_axis (N m : ℕ) (β h s : ℝ) (e : Point)
    (hs : 0 < s) :
    axisExpectation N m β h s e = midpointExpectation N m β h s := by
  let F (X : ℕ → Point) := Complex.exp (Complex.I * ↑(h * N * midpointQ N m β (closePath N X))) *
    returnKernel s (X 0, X N)
  have hc : Continuous F := by
    unfold F midpointQ midpointHeight closePath
    fun_prop
  change _ = pathExpectation β N F
  rw [← pathExpectation_act β N (frame e) hc.measurable, axisExpectation]
  congr 1
  funext X
  simp only [F, returnKernel_act s hs, midpointQ, axisMidpointQ, axisMidpointHeight,
    midpointHeight, closePath, height_frame]

end Pendulum.Spherical
