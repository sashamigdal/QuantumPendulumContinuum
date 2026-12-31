module

public import Spherical.ContactAxis
public import Spherical.IncrementLimit
public import Spherical.VectorResponse

/-!
# The two leading terms of the separated pair

All finite contacts on the original closed path are included in the
left-hand side. Their difference from the stated linear combination
of the increment and the projected mean vanishes after scaling by N.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

theorem leading_integral {N : ℕ} (m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) :
    weightedVertex m β h north hb hs (leadingWeight m β) =
      (((1/2 - (m:ℝ)/N)/2:ℝ):ℂ) * (weightedVertex m β h north hb hs (incrementWeight m β) +
        weightedVertex m β h north hb hs (radialWeight m β)) -
        weightedVertex m β h north hb hs (curlProduct m β) := by
  let μ := closedPathMeasure β hb N hs
  have hi (f : Polygon N → ℝ) (hf : Continuous f) :
      Integrable (fun X => (f X:ℂ)*vertexObservable N m β h north X) μ :=
    (hf.ofReal.mul (vertexObservable N m β h north).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₁ := hi _ (incrementWeight_continuous N m β)
  have h₂ := hi _ (radialWeight_continuous N m β)
  have h₃ := hi _ (curlProduct_continuous N m β)
  have ha := (h₁.add h₂).const_mul (((1/2 - (m:ℝ)/N)/2:ℝ):ℂ)
  simp only [Pi.add_apply] at ha
  unfold weightedVertex
  rw [← integral_add h₁ h₂, ← integral_const_mul,
    ← integral_sub ha h₃]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [leadingWeight,incrementWeight,radialWeight,curlProduct,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem separated_reduction {N m : ℕ → ℕ} {β h : ℕ → ℝ} {ξ x h₀ : ℝ}
    (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) (e : ℕ → Point) :
    Tendsto (fun n => (N n:ℂ) * weightedVertex (m n) (β n) (h n) (e n) (hb n) (h6 n)
      (pairWeight (m n) (β n)) - (((1/2 - (m n:ℝ)/N n)/2:ℝ):ℂ) *
        ((N n:ℂ) * weightedVertex (m n) (β n) (h n) north (hb n) (h6 n)
          (incrementWeight (m n) (β n)) +
        (N n:ℂ) * weightedVertex (m n) (β n) (h n) north (hb n) (h6 n)
          (radialWeight (m n) (β n)))) atTop (𝓝 0) := by
  have hi := (marks_interior hN hx hy hm).mono fun _ h => h.2.le
  have hr := contact_remainder_limit hb h6 he hN hi hξ hs h (fun _ => north)
  have hc := curlProduct_limit hb h6 hN hx hy hξ hm hs hh
  have ht := hr.sub hc
  rw [sub_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [leading_integral, paired_vertex_axis _ _ _ (e n)]
  ring

/-- The numerator with both insertions, in the convention of (S36.3).
The factor of four converts κ/2 into κ/8. The increment already
contains the two radius factors and the sign of the second mark. -/
def vorticityNumerator (even : Bool) (x ξ h : ℝ) : ℂ :=
  4 * (incrementHeatTrace even x ξ h + radialHeatTrace even x ξ h)

def pairHeatTrace (even : Bool) (x ξ h : ℝ) : ℂ :=
  ((1/2:ℂ)-x)/8 * vorticityNumerator even x ξ h

end Pendulum.Spherical
