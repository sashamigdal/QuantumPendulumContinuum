module

public import Spherical.SharpPairContinuous
public import Spherical.AverageL2
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# The sharp two-step comparison on all of L² (S38.22)

The physical modulus is a Lipschitz map on L². The order relation
on real L² is closed, so the comparison on continuous inputs extends
to all classes. The spherical transform identifies the left hand side
with the actual gauged pair minus the free pair. The right hand side
is the free pair applied to the modulus before averaging.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

namespace SharpPair

theorem lip_norm : LipschitzWith 1 (fun z : ℂ => ‖z‖) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs] using abs_norm_sub_norm_le x y

def radius : SphereL2 → Lp ℝ 2 uniform := lip_norm.compLp (norm_zero)

theorem radius_ae (f : SphereL2) : ⇑(radius f) =ᵐ[uniform] fun x => ‖f x‖ :=
  lip_norm.coeFn_compLp (norm_zero) f

theorem radius_cont : Continuous radius := lip_norm.continuous_compLp (norm_zero)

end SharpPair

open SharpPair

/-- Pointwise modulus of a complex L² function on the sphere, embedded
in the complex L² space for application of the spherical step. -/
def sphereModulus (f : SphereL2) : SphereL2 :=
  Complex.ofRealCLM.compLpL 2 uniform (radius f)

theorem sphereModulus_ae (f : SphereL2) :
    ⇑(sphereModulus f) =ᵐ[uniform] fun x => (‖f x‖ : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (radius f), radius_ae f] with x hx ha
  rw [sphereModulus, hx, ha]
  rfl

theorem sphereModulus_le (f : SphereL2) : ‖sphereModulus f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [sphereModulus_ae f] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

namespace SharpPair

private theorem modulus_cont : Continuous sphereModulus :=
  (Complex.ofRealCLM.compLpL 2 uniform).continuous.comp radius_cont

private theorem modulus_include (f : C(Point,ℂ)) :
    sphereModulus (includeC f) = includeC (absolute f) := by
  apply Lp.ext
  filter_upwards [sphereModulus_ae (includeC f), includeC_ae f, includeC_ae (absolute f)]
    with x hm hf ha
  rw [hm,hf,ha]
  rfl

private theorem fourier_step {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4) (f : C(Point,ℂ)) :
    fourier (includeC (average δ f)) = step δ (fourier (includeC f)) := by
  rw [← fullStep_eq_step _ ⟨hd,hu⟩, fourier_average _ ⟨hd, by linarith⟩]

private theorem defect_include {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4)
    (b : ℝ) (f : C(Point,ℂ)) :
    fourier.symm ((pair δ b - step δ ^ 2) (fourier (includeC f))) =
      includeC (tilted δ b f - average δ (average δ f)) := by
  apply fourier.injective
  rw [fourier.apply_symm_apply, map_sub, map_sub, tilted, fourier_phase,
    fourier_step hd hu, fourier_phase, fourier_phase, fourier_step hd hu,
    fourier_phase, fourier_step hd hu, fourier_step hd hu, sq]
  rfl

private theorem order_closed (A B : SphereL2 → SphereL2) (ha : Continuous A)
    (hb : Continuous B) (c : ℝ) (ht : ∀ f : C(Point,ℂ),
      ∀ᵐ x ∂uniform, ‖A (includeC f) x‖ ≤ c * (B (includeC f) x).re)
    (f : SphereL2) :
    ∀ᵐ x ∂uniform, ‖A f x‖ ≤ c * (B f x).re := by
  let re := Complex.reCLM.compLpL 2 uniform
  have h (g : SphereL2) : (∀ᵐ x ∂uniform, ‖A g x‖ ≤ c * (B g x).re) ↔
      radius (A g) ≤ c • re (B g) := by
    rw [← Lp.coeFn_le]
    refine Filter.eventually_congr ?_
    filter_upwards [radius_ae (A g), Lp.coeFn_smul c (re (B g)),
      Complex.reCLM.coeFn_compLpL (B g)] with x hx hy hz
    change (‖A g x‖ ≤ c * (B g x).re) ↔ (radius (A g) x ≤ (c • re (B g)) x)
    rw [hx,hy,Pi.smul_apply]
    change _ ↔ _ ≤ c * (Complex.reCLM.compLpL 2 uniform (B g)) x
    rw [hz]
    rfl
  rw [h]
  induction f using includeC_dense.induction_on with
  | hp =>
    exact isClosed_le (radius_cont.comp ha) ((continuous_const (y := c)).smul (re.continuous.comp hb))
  | ih g => exact (h _).mp (ht g)

end SharpPair

/-- Equation S38.22, pointwise almost everywhere for an arbitrary L² input.
Both operators on the left are the harmonic matrices in the block limit. -/
theorem pair_domination {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4)
    (b : ℝ) (f : SphereL2) :
    ∀ᵐ x ∂uniform, ‖fourier.symm ((pair δ b - step δ ^ 2) (fourier f)) x‖ ≤
      (|b| + b^2 / 2) * δ^2 * ((transport δ ^ 2) (sphereModulus f) x).re := by
  have h : 0 < δ ∧ δ < Real.pi := ⟨hd, by linarith⟩
  refine SharpPair.order_closed (fun v => fourier.symm ((pair δ b - step δ ^ 2) (fourier v)))
    (fun v => (transport δ ^ 2) (sphereModulus v))
    (fourier.symm.continuous.comp ((pair δ b - step δ ^ 2).continuous.comp fourier.continuous))
    ((transport δ ^ 2).continuous.comp SharpPair.modulus_cont) _ ?_ f
  intro g
  rw [SharpPair.defect_include hd hu, SharpPair.modulus_include, sq (transport δ),
    show (transport δ * transport δ) (includeC (absolute g)) =
      transport δ (transport δ (includeC (absolute g))) from rfl, transport_includeC δ h, transport_includeC δ h]
  filter_upwards [includeC_ae (tilted δ b g - average δ (average δ g)),
    includeC_ae (average δ (average δ (absolute g)))] with x hx hy
  rw [hx,hy,sub_apply]
  exact continuous_bound hd hu b x g

/-- In terms of an arbitrary representative the positive majorant is exactly the
iterated circle average of the modulus. -/
theorem pair_domination_rep {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4)
    (b : ℝ) (f : SphereL2) {g : Point → ℂ} (hg : ⇑f =ᵐ[uniform] g) :
    ∀ᵐ x ∂uniform, ‖fourier.symm ((pair δ b - step δ ^ 2) (fourier f)) x‖ ≤
      (|b| + b^2 / 2) * δ^2 * (avgFun δ (avgFun δ (fun z => (‖g z‖ : ℂ))) x).re := by
  have h : 0 < δ ∧ δ < Real.pi := ⟨hd, by linarith⟩
  have e : ⇑(sphereModulus f) =ᵐ[uniform] fun z => (‖g z‖ : ℂ) := by
    filter_upwards [sphereModulus_ae f,hg] with x hx hy
    rw [hx,hy]
  have h₁ := transport_ae_of_rep δ h _ e
  have h₂ := transport_ae_of_rep δ h _ h₁
  filter_upwards [pair_domination hd hu b f,h₂] with x hx hy
  rw [← hy]
  exact hx

/-- The sharp operator norm comparison for the gauged harmonic pair. -/
theorem pair_norm_sharp {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4) (b : ℝ) :
    ‖pair δ b - step δ ^ 2‖ ≤ (|b| + b^2 / 2) * δ^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (comparisonCoeff_nonneg b δ)
  intro v
  obtain ⟨f,rfl⟩ := fourier.surjective v
  have h₁ : ‖fourier.symm ((pair δ b - step δ ^ 2) (fourier f))‖ ≤
      comparisonCoeff b δ * ‖(transport δ ^ 2) (sphereModulus f)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [pair_domination hd hu b f] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (comparisonCoeff_nonneg b δ))
  have ht (g : SphereL2) : ‖transport δ g‖ ≤ ‖g‖ := by
    rw [← fourier.norm_map (transport δ g), fourier_transport, fullStep_eq_step _ ⟨hd,hu⟩,
      ← fourier.norm_map g]
    exact contraction (step_norm _) _
  rw [fourier.symm.norm_map, sq (transport δ)] at h₁
  rw [fourier.norm_map]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    ((ht _).trans ((ht _).trans (sphereModulus_le _))) (comparisonCoeff_nonneg b δ))

end Pendulum.Spherical
