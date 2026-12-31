module

public import Spherical.FieldLimit
public import Spherical.PathProbability

/-!
# Projected mean in the vertex expectation

For the physical field pair, the common polar increment couples to
the sum of unit directions. Multiplying the mean by N therefore leaves
the factor r/i in front of the trace derivative. The radius r tends
to one half. We give the result with and without normalization.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

def meanHeatTrace (even : Bool) (x ξ h : ℝ) : ℂ :=
  ((1/2:ℝ):ℂ) / Complex.I *
    commonResponse even (h/(2*x)) (-h/(2*(1-x))) (ξ^2*x) (ξ^2*(1-x))

theorem meanHeatTrace_deriv (even : Bool) {x ξ : ℝ}
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    meanHeatTrace even x ξ h = ((1/2:ℝ):ℂ) / Complex.I *
      deriv (commonTrace even (h/(2*x)) (-h/(2*(1-x))) (ξ^2*x) (ξ^2*(1-x))) 0 := by
  have := sub_pos.mpr hy
  rw [meanHeatTrace, (commonTrace_deriv _ _ _ (by positivity) (by positivity)).deriv]

theorem commonTrace_zero (even : Bool) {x : ℝ} (hx : 0 < x) (hy : x < 1) (ξ h : ℝ) :
    commonTrace even (h/(2*x)) (-h/(2*(1-x))) (ξ^2*x) (ξ^2*(1-x)) 0 =
      vertexHeatTrace even x ξ h := by
  rw [commonTrace, add_zero, add_zero, vertexZ_eq hx hy h]
  rfl

variable {N m : ℕ → ℕ} {β h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}

theorem physical_field_limit (hN : Tendsto N atTop atTop)
    (hx : 0 < x) (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
    (hd : Tendsto (fun n => Real.pi - β n) atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => coupling (N n) (m n) (β n) (h n)) atTop (𝓝 (h₀/(2*x))) := by
  refine (field_limit hN hx hm hd hh).congr' ?_
  exact .of_forall fun n => by simpa only [field, sub_sub_cancel] using
    (coupling_slow (N n) (m n) (Real.pi-β n) (h n)).symm

theorem physical_radius_limit
    (hd : Tendsto (fun n => Real.pi - β n) atTop (𝓝 0)) :
    Tendsto (fun n => polygonRadius (β n)) atTop (𝓝 (1/2)) := by
  have hβ : Tendsto β atTop (𝓝 Real.pi) := by simpa using hd.const_sub Real.pi
  have hsin := (Real.continuous_sin.tendsto _).comp (hβ.div_const 2)
  rw [Real.sin_pi_div_two] at hsin
  simpa only [mul_one, Function.comp_apply, polygonRadius] using!
    (tendsto_const_nhds (x := (1:ℝ))).div (hsin.const_mul 2) (by norm_num)

/-- The projected mean is taken along the vertex phase axis. It costs
one power of N in the integral, with a finite limiting coefficient. -/
theorem axisMean_vertex_limit
    (e : Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (h6 : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi - β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) e X : ℂ) *
        vertexObservable (N n) (m n) (β n) (h n) e X
        ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (meanHeatTrace even x ξ h₀)) ∧
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) e X : ℂ) *
        vertexObservable (N n) (m n) (β n) (h n) e X
        ∂closedPathProbability (β n) (hb n) (N n) (h6 n) (he n))
      atTop (𝓝 (meanHeatTrace even x ξ h₀ / heatTrace calculus rotor x ξ 0)) := by
  have hi := marks_interior hN hx hy hm
  have hle := hi.mono fun _ h => h.2.le
  have hy' := sub_pos.mpr hy
  have hm' := complement_fraction hN hle hm
  obtain ⟨hd,_,ht⟩ := arc_scaling hN hx hξ hm hs
  have hu := (arc_scaling hN hy' hξ hm' hs).2.2
  have h₁ := physical_field_limit hN hx hm hd hh
  have h₂ := physical_field_limit (m := N-m) hN hy' hm' hd hh.neg
  have hp : ∀ᶠ n in atTop, 0 < Real.pi - β n := .of_forall fun n => sub_pos.mpr (hb n).2
  have hv := vertexTrace_deriv_limit hN (.of_forall he) hle hpar (by positivity) (by positivity)
    hd hp h₁ h₂ ht hu
  have hv' := ((physical_radius_limit hd).ofReal.div_const Complex.I).mul hv
  have hf : Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) e X : ℂ) *
        vertexObservable (N n) (m n) (β n) (h n) e X
        ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (meanHeatTrace even x ξ h₀)) := by
    refine hv'.congr' ?_
    filter_upwards [hle] with n hn
    rw [axisMean_vertex_trace _ _ _ _ _ (hb n) (he n) (h6 n) hn, ← mul_assoc]
    congr 1
    have hh : (N n:ℂ) ≠ 0 := by exact_mod_cast (show N n ≠ 0 from by have := h6 n; omega)
    field_simp
  have hw := vertex_normalization hN (.of_forall he) hx hy hξ hm hs
  refine ⟨hf, (hf.div hw (heatTrace_ne_zero rotor rotor_zero hx hy hξ)).congr' ?_⟩
  filter_upwards [hi] with n hn
  rw [Pi.div_apply, closedPathProbability_integral, sub_sub_cancel, vertexWalk_zero _ _ _ hn.1 hn.2,
    mul_div_assoc]

end Pendulum.Spherical
