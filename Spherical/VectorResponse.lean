module

public import Spherical.RadialMean
public import Spherical.SourceLimit
public import Spherical.Tilting

/-!
# Response of the rotor with both endpoints marked

Use a common source z e at fixed endpoint observables A and F.
Its derivative introduces the component of the physical polygon
mean along e. The factor r/i tends to 1/(2i).
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

def markedSource (even : Bool) (x ξ h : ℝ) (e : Point) (A F : C(Point,ℂ)) : ℝ → ℂ :=
  tiltHeatTrace even e (vertexOp F) (vertexOp A) (h/(2*x)) (-h/(2*(1-x))) (ξ^2*x) (ξ^2*(1-x))

def meanResponse (even : Bool) (x ξ h : ℝ) (e : Point) (A F : C(Point,ℂ)) : ℂ :=
  ((1/2:ℝ):ℂ) / Complex.I * deriv (markedSource even x ξ h e A F) 0

def radialHeatTrace (even : Bool) (x ξ h : ℝ) : ℂ :=
  ∑ i, ∑ j, (meanResponse even x ξ h (cartesian j) (component i) (projectionEntry i j) -
    meanResponse even x ξ h (cartesian j) (projectionEntry i j) (component i))

theorem endpointObservable_bound (N m : ℕ) (β h : ℝ) (A F : C(Point,ℂ)) :
    ‖endpointObservable N m β h A F‖ ≤ ‖A‖*‖F‖ := by
  refine (ContinuousMap.norm_le _ (by positivity : 0 ≤ ‖A‖*‖F‖)).mpr fun X => ?_
  have hV : ‖vertexObservable N m β h north X‖ = 1 := by
    simp [vertexObservable,Complex.norm_exp]
  rw [endpointObservable,mul_apply,norm_mul,hV,mul_one]
  simp only [ContinuousMap.coe_mk,norm_mul]
  exact mul_le_mul (A.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

variable {N m : ℕ → ℕ} {β h : ℕ → ℝ} {ξ x h₀ : ℝ} {even : Bool}
  (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
  (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop) (hξ : 0 < ξ)
  (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))

include he hN hξ hs in
theorem meanResponse_of_source (e : Point) (A F : C(Point,ℂ))
    (hg : ∀ z : ℝ, Tendsto (fun n => sourceIntegral (β n) (hb n) (N n) (h6 n)
      (endpointObservable (N n) (m n) (β n) (h n) A F) e z)
      atTop (𝓝 (markedSource even x ξ h₀ e A F z))) :
    DifferentiableAt ℝ (markedSource even x ξ h₀ e A F) 0 ∧
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) e X : ℂ) *
      endpointObservable (N n) (m n) (β n) (h n) A F X
      ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (meanResponse even x ξ h₀ e A F)) :=
  source_derivative_limit e hb h6 he hN hξ hs
    (fun n => endpointObservable (N n) (m n) (β n) (h n) A F)
    (.of_forall fun _ => endpointObservable_bound _ _ _ _ A F) hg

end Pendulum.Spherical
