module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Representation of a positive complex functional on a compact space

The closed walk is specified by complex expectations. To apply the real
Riesz–Markov theorem, restrict the functional to real test functions.
Complex linearity then recovers the integrals of all complex tests.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.PathRiesz
open MeasureTheory
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

def liftReal : C(X,ℝ) →L[ℝ] C(X,ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ X

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem liftReal_apply (f : C(X,ℝ)) (x : X) : liftReal f x = (f x : ℂ) := rfl

variable (L : C(X,ℂ) →L[ℂ] ℂ)
  (hL : ∀ f, (∀ x, 0 ≤ (f x).re) → 0 ≤ (L f).re)

def realPart : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (L (liftReal f.toContinuousMap)).re
      map_add' := by
        intro f g
        change (L (liftReal (f.toContinuousMap + g.toContinuousMap))).re = _
        rw [map_add, map_add, Complex.add_re]
      map_smul' := by
        intro c f
        change (L (liftReal (c • f.toContinuousMap))).re = c • _
        rw [map_smul, L.map_smul_of_tower, Complex.smul_re] }
    (fun f hf => hL _ fun x => show (0:ℝ) ≤ f x from hf x)

def measure : Measure X := RealRMK.rieszMeasure (realPart L hL)

instance : IsFiniteMeasure (measure L hL) := by
  unfold measure
  infer_instance

instance : (measure L hL).Regular := by
  unfold measure
  infer_instance

theorem integral_real (f : C(X, ℝ)) :
    (∫ x, f x ∂measure L hL) = (L (liftReal f)).re :=
  RealRMK.integral_rieszMeasure (realPart L hL) (CompactlySupportedContinuousMap.continuousMapEquiv f)

theorem integral_liftReal (f : C(X, ℝ)) :
    (∫ x, liftReal f x ∂measure L hL) = L (liftReal f) := by
  have hI := hL (Complex.I • liftReal f) (fun x => by
    rw [smul_apply, smul_eq_mul, Complex.I_mul_re, liftReal_apply]; simp)
  have hI' := hL (-(Complex.I • liftReal f)) (fun x => by
    rw [neg_apply, Complex.neg_re, smul_apply, smul_eq_mul, Complex.I_mul_re, liftReal_apply]; simp)
  rw [map_smul, smul_eq_mul, Complex.I_mul_re] at hI
  rw [map_neg, Complex.neg_re, map_smul, smul_eq_mul, Complex.I_mul_re] at hI'
  simp only [liftReal_apply, integral_complex_ofReal, integral_real L hL]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact le_antisymm (by simpa using hI') (neg_nonneg.mp hI)

theorem integral (f : C(X,ℂ)) : (∫ x, f x ∂measure L hL) = L f := by
  let u : C(X,ℝ) := ⟨fun x => (f x).re, f.continuous.re⟩
  let v : C(X,ℝ) := ⟨fun x => (f x).im, f.continuous.im⟩
  have hsplit : f = liftReal u + Complex.I • liftReal v := by
    ext x : 1
    rw [add_apply, smul_apply, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im _).symm
  have hi (g : C(X,ℂ)) : Integrable g (measure L hL) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hsplit, map_add, map_smul]
  simp only [add_apply, smul_apply]
  rw [integral_add (hi (liftReal u)) (show Integrable (fun x => Complex.I • liftReal v x) (measure L hL) from
    (hi (liftReal v)).smul Complex.I),
    integral_smul, integral_liftReal, integral_liftReal]

theorem preserving [HasOuterApproxClosed X] (g : C(X,X))
    (h : ∀ f, L (f.comp g) = L f) :
    MeasurePreserving g (measure L hL) (measure L hL) := by
  refine ⟨g.continuous.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  rw [integral_map g.continuous.aemeasurable f.continuous.aestronglyMeasurable]
  let F : C(X,ℝ) := ⟨f, f.continuous⟩
  change (∫ x, (F.comp g) x ∂measure L hL) = ∫ x, F x ∂measure L hL
  rw [integral_real, integral_real, ← h (liftReal F)]
  rfl

end Pendulum.Spherical.PathRiesz
