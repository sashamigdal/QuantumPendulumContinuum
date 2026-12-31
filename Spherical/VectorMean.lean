module

public import Spherical.TiltSource
public import Spherical.VectorField
public import Spherical.VectorResponse

/-!
# All components of the physical mean with endpoint observations

The common source shifts the two fields by the same vector. The
limit of the real characteristic function and the uniform second
moment give differentiability at zero and the limit of the mean.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

variable {N m : ℕ → ℕ} {β h : ℕ → ℝ} {ξ x h₀ : ℝ} {even : Bool}
  (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
  (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
  (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
  (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
  (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
  (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
  (hh : Tendsto h atTop (𝓝 h₀))

include he hN hpar hx hy hξ hm hs hh

theorem markedSource_limit (e : Point) (A F : C(Point,ℂ)) (z : ℝ) :
    Tendsto (fun n => sourceIntegral (β n) (hb n) (N n) (h6 n)
      (endpointObservable (N n) (m n) (β n) (h n) A F) e z)
      atTop (𝓝 (markedSource even x ξ h₀ e A F z)) := by
  have hi := marks_interior hN hx hy hm
  have hy' := sub_pos.mpr hy
  have hm' := complement_fraction hN (hi.mono fun _ h => h.2.le) hm
  obtain ⟨hd,hk,ht⟩ := arc_scaling hN hx hξ hm hs
  have hu := (arc_scaling hN hy' hξ hm' hs).2.2
  have h₁ := physical_field_limit hN hx hm hd hh
  have h₂ := physical_field_limit (m := N-m) hN hy' hm' hd hh.neg
  have hp : ∀ᶠ n in atTop, 0 < Real.pi - β n := .of_forall fun n => sub_pos.mpr (hb n).2
  refine (tiltTrace_limit (N := N) (m := m) even e (vertexOp F) (vertexOp A) z
    (by positivity) (by positivity) hd hp h₁ h₂ ht hu).congr' ?_
  filter_upwards [hpar,hi,hd.eventually_le_const (by positivity : 0 < Real.pi/4),
    hk.eventually (eventually_ge_atTop 1)] with n hn hi' hd' hk'
  rw [tilt_source_trace _ _ _ _ _ (hb n) hd' (he n) (h6 n) (by omega) hi'.2, hn]
  rfl

theorem vector_mean_limit (e : Point) (A F : C(Point,ℂ)) :
    DifferentiableAt ℝ (markedSource even x ξ h₀ e A F) 0 ∧
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) e X : ℂ) *
      endpointObservable (N n) (m n) (β n) (h n) A F X
      ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (meanResponse even x ξ h₀ e A F)) :=
  meanResponse_of_source hb h6 he hN hξ hs e A F
    (markedSource_limit hb h6 he hN hpar hx hy hξ hm hs hh e A F)

theorem radial_limit :
    Tendsto (fun n => (N n:ℂ) * weightedVertex (m n) (β n) (h n) north (hb n) (h6 n)
      (radialWeight (m n) (β n))) atTop (𝓝 (radialHeatTrace even x ξ h₀)) := by
  have H := vector_mean_limit hb h6 he hN hpar hx hy hξ hm hs hh
  refine (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (H (cartesian j) (component i) (projectionEntry i j)).2.sub
      (H (cartesian j) (projectionEntry i j) (component i)).2).congr' ?_
  exact .of_forall fun n => (radial_integral (m n) (β n) (h n) (hb n) (h6 n)).symm

end Pendulum.Spherical
