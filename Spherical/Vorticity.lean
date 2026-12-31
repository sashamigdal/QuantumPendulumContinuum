module

public import Spherical.PairReduction
public import Spherical.VectorMean

/-!
# Two vorticity insertions at separated marks

The finite observable is the product of the two midpoint curls with
the oriented contact corrections of (S8.7), omitting the common ν².
The vertex phase uses the actual vertices of the polygon. The limit
retains the two endpoint phases and the parity of the separation.
Both the integral and its probability normalization are given below.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

/-- The sequential form of Proposition S38.19. The phase axis may
vary with N. The only restrictions on the limiting parameters are
0 < x < 1 and ξ > 0. -/
theorem vorticity_limit {N m : ℕ → ℕ} {β h : ℕ → ℝ} {ξ x h₀ : ℝ} {even : Bool}
    (e : ℕ → Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
    (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (N n:ℂ) * ∫ X, (pairWeight (m n) (β n) X : ℂ) *
      vertexObservable (N n) (m n) (β n) (h n) (e n) X
      ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (pairHeatTrace even x ξ h₀)) ∧
    Tendsto (fun n => (N n:ℂ) * ∫ X, (pairWeight (m n) (β n) X : ℂ) *
      vertexObservable (N n) (m n) (β n) (h n) (e n) X
      ∂closedPathProbability (β n) (hb n) (N n) (h6 n) (he n))
      atTop (𝓝 (pairHeatTrace even x ξ h₀ / heatTrace calculus rotor x ξ 0)) := by
  have ha := increment_limit hb h6 he hN hpar hx hy hξ hm hs hh
  have hb' := radial_limit hb h6 he hN hpar hx hy hξ hm hs hh
  have hc := separated_reduction hb h6 hN (.of_forall he) hx hy hξ hm hs hh e
  have ht := hc.add ((((hm.const_sub (1/2)).div_const 2).ofReal).mul (ha.add hb'))
  rw [zero_add, show (((1/2-x)/2:ℝ):ℂ) *
      (incrementHeatTrace even x ξ h₀ + radialHeatTrace even x ξ h₀) =
      pairHeatTrace even x ξ h₀ by unfold pairHeatTrace vorticityNumerator; push_cast; ring] at ht
  have hl : Tendsto (fun n => (N n:ℂ) * weightedVertex (m n) (β n) (h n) (e n)
      (hb n) (h6 n) (pairWeight (m n) (β n))) atTop (𝓝 (pairHeatTrace even x ξ h₀)) := by
    refine ht.congr' (.of_forall fun n => ?_)
    exact sub_add_cancel _ _
  have hw := vertex_normalization hN (.of_forall he) hx hy hξ hm hs
  refine ⟨hl,(hl.div hw (heatTrace_ne_zero rotor rotor_zero hx hy hξ)).congr' ?_⟩
  filter_upwards [marks_interior hN hx hy hm] with n hn
  rw [Pi.div_apply, closedPathProbability_integral, sub_sub_cancel, vertexWalk_zero _ _ _ hn.1 hn.2,
    mul_div_assoc]
  rfl

end Pendulum.Spherical
