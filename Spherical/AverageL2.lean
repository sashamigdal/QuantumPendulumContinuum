module

public import Spherical.Multiplication

/-!
# The spherical step on all of L²

The point reached by one step from uniform probability is again uniform.
This gives the L¹ contraction directly by Fubini, so the continuous
identification with the diagonal matrix passes to every L² representative.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame

/-- Marginal of the second endpoint, without restrictions on the step angle. -/
theorem neighbor_preserving (β : ℝ) :
    MeasurePreserving (fun p : Point × Circle => neighbor p.1 β p.2)
      (uniform.prod direction) uniform := by
  refine ⟨neighbor_measurable β, ?_⟩
  ext s hs
  let F := s.indicator (fun _ => (1 : ℂ))
  have hF : Measurable F := measurable_const.indicator hs
  have hB (x : Point) : ‖F x‖ ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [F, hx]
  have hi : Integrable (fun p : Point × Circle => F (neighbor p.1 β p.2))
      (uniform.prod direction) :=
    (integrable_const (1 : ℝ)).mono' (hF.comp (neighbor_measurable β)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hB (neighbor p.1 β p.2))
  have e : (∫ x, F x ∂(uniform.prod direction).map
      (fun p : Point × Circle => neighbor p.1 β p.2)) = ∫ x, F x ∂uniform := by
    rw [integral_map (neighbor_measurable β).aemeasurable hF.aestronglyMeasurable,
      integral_prod _ hi]
    exact avgFun_stationary β hF hB
  rw [← measureReal_eq_measureReal_iff]
  simpa only [F, integral_indicator hs, setIntegral_const, Complex.real_smul, mul_one,
    Complex.ofReal_inj] using e

theorem integrable_neighbor (β : ℝ) {f : Point → ℂ} (hf : Integrable f uniform) :
    Integrable (fun p : Point × Circle => f (neighbor p.1 β p.2)) (uniform.prod direction) :=
  ((neighbor_preserving β).integrable_comp hf.aestronglyMeasurable).mpr hf

theorem avgFun_integrable (β : ℝ) {f : Point → ℂ} (hf : Integrable f uniform) :
    Integrable (avgFun β f) uniform :=
  (integrable_neighbor β hf).integral_prod_left

theorem avgFun_integral_sub_le (β : ℝ) {f g : Point → ℂ}
    (hf : Integrable f uniform) (hg : Integrable g uniform) :
    (∫ x, ‖avgFun β f x - avgFun β g x‖ ∂uniform) ≤ ∫ x, ‖f x - g x‖ ∂uniform := by
  have hF := integrable_neighbor β hf
  have hG := integrable_neighbor β hg
  have hN := (hF.sub' hG).norm
  have hm : AEStronglyMeasurable (fun x => ‖f x - g x‖)
      ((uniform.prod direction).map (fun p : Point × Circle => neighbor p.1 β p.2)) := by
    rw [(neighbor_preserving β).map_eq]
    exact (hf.sub' hg).norm.aestronglyMeasurable
  have he := integral_map (neighbor_measurable β).aemeasurable hm
  rw [(neighbor_preserving β).map_eq, integral_prod _ hN] at he
  unfold avgFun
  rw [he, ← integral_fn_integral_sub (fun z : ℂ => ‖z‖) hF hG]
  exact integral_mono (hF.sub' hG).integral_prod_left.norm hN.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)

/-- The step operator conjugated back to spherical probability space. -/
def transport (β : ℝ) : SphereL2 →L[ℂ] SphereL2 :=
  fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fullStep β).comp fourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem fourier_transport (β : ℝ) (f : SphereL2) :
    fourier (transport β f) = fullStep β (fourier f) :=
  fourier.apply_symm_apply _

theorem transport_includeC (β : ℝ) (h : 0 < β ∧ β < Real.pi) (g : C(Point, ℂ)) :
    transport β (includeC g) = includeC (average β g) := by
  apply fourier.injective
  rw [fourier_transport, fourier_average β h]

private theorem integral_norm_le_L2 (f : SphereL2) :
    (∫ x, ‖f x‖ ∂uniform) ≤ ‖f‖ := by
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f), ← toReal_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem integral_norm_sub_le (f g : SphereL2) {u v : Point → ℂ}
    (hu : ⇑f =ᵐ[uniform] u) (hv : ⇑g =ᵐ[uniform] v) :
    (∫ x, ‖u x - v x‖ ∂uniform) ≤ ‖f - g‖ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_le_L2 (f - g))
  filter_upwards [hu, hv, Lp.coeFn_sub f g] with x h₁ h₂ he
  rw [he, Pi.sub_apply, h₁, h₂]

private theorem integrable_L2 (f : SphereL2) : Integrable (⇑f) uniform :=
  (Lp.memLp f).integrable (by norm_num)

/-- The geometric formula holds for every representative of the input class.
The exceptional set of starting points may depend on that representative. -/
theorem transport_ae_of_rep (β : ℝ) (h : 0 < β ∧ β < Real.pi) (f : SphereL2)
    {u : Point → ℂ} (hu : ⇑f =ᵐ[uniform] u) :
    ⇑(transport β f) =ᵐ[uniform] avgFun β u := by
  have hu' := (integrable_L2 f).congr hu
  let d := ∫ x, ‖transport β f x - avgFun β u x‖ ∂uniform
  have hi := ((integrable_L2 (transport β f)).sub' (avgFun_integrable β hu')).norm
  have bound (v : SphereL2) : d ≤ ‖transport β f - transport β v‖ + ‖f - v‖ := by
    induction v using includeC_dense.induction_on with
    | hp => exact isClosed_le continuous_const (by fun_prop)
    | ih g =>
      have hg : Integrable (⇑g) uniform := g.continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
      have havg := avgFun_integrable β hg
      have he : ⇑(transport β (includeC g)) =ᵐ[uniform] avgFun β g := by
        rw [transport_includeC β h]
        exact includeC_ae (average β g)
      have i₁ := ((integrable_L2 (transport β f)).sub' havg).norm
      have i₂ := ((avgFun_integrable β hu').sub' havg).norm
      have h₁ := integral_norm_sub_le (transport β f) (transport β (includeC g))
        (Filter.EventuallyEq.refl _ _) he
      have h₂ := (avgFun_integral_sub_le β hu' hg).trans
        (integral_norm_sub_le f (includeC g) hu (includeC_ae g))
      refine le_trans ?_ (add_le_add h₁ h₂)
      rw [← integral_add i₁ i₂]
      apply integral_mono hi (i₁.add i₂)
      intro x
      change ‖transport β f x - avgFun β u x‖ ≤
        ‖transport β f x - avgFun β g x‖ + ‖avgFun β u x - avgFun β g x‖
      rw [norm_sub_rev (avgFun β u x)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hd : d = 0 := le_antisymm (by simpa using bound f) (integral_nonneg fun _ => norm_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi).mp hd
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem transport_ae (β : ℝ) (h : 0 < β ∧ β < Real.pi) (f : SphereL2) :
    ⇑(transport β f) =ᵐ[uniform] avgFun β f :=
  transport_ae_of_rep β h f (Filter.EventuallyEq.refl _ _)

end Pendulum.Spherical
