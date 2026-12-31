module

public import Spherical.PathProbability
public import Spherical.VertexUniform

/-!
# Closed path law and its two endpoint phases

At a fixed length, the regularized open-path expectation determines a
unique finite measure on the space of all vertex configurations. The
vertex observable on this measure has a parity-dependent continuum limit.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

/-- The test functions here can depend jointly on all N vertices. -/
theorem closed_path_extension (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    ∃! μ : Measure (Polygon N), IsFiniteMeasure μ ∧
      ∀ F : C(Polygon N,ℂ), Tendsto (fun s => pathExpectation β N (fun X =>
        F (prefixPath N X) * returnKernel s (X 0, X N))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ X, F X ∂μ)) := by
  refine ⟨closedPathMeasure β hb N hn, ⟨inferInstance, closedPathMeasure_path_limit β hb N hn⟩, ?_⟩
  rintro μ ⟨hμ,hm⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : C(Polygon N,ℂ) := ⟨fun X => f X, f.continuous.ofReal⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact tendsto_nhds_unique (hm F) (closedPathMeasure_path_limit β hb N hn F)

/-- Integration of the true vertex observable under the unnormalized
measure and under the closed-walk probability, for any measuring axis.
The physical angles β appear directly in both integrals. -/
theorem vertex_integral_limit {N m : ℕ → ℕ} {β h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}
    (e : Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (h6 : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi - β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => ∫ X, vertexObservable (N n) (m n) (β n) (h n) e X
        ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (vertexHeatTrace even x ξ h₀)) ∧
    Tendsto (fun n => ∫ X, vertexObservable (N n) (m n) (β n) (h n) e X
        ∂closedPathProbability (β n) (hb n) (N n) (h6 n) (he n))
      atTop (𝓝 (vertexHeatTrace even x ξ h₀ / heatTrace calculus rotor x ξ 0)) := by
  have hi := marks_interior hN hx hy hm
  constructor
  · refine (vertex_limit (δ := fun n => Real.pi-β n) hN (.of_forall he) hpar
      hx hy hξ hm hs hh).congr' ?_
    filter_upwards [hi] with n hn
    rw [sub_sub_cancel, vertexObservable_integral _ _ _ _ _ (hb n) (h6 n) hn.1 hn.2]
  · refine (vertex_ratio_limit (δ := fun n => Real.pi-β n) hN (.of_forall he) hpar
      hx hy hξ hm hs hh).congr' ?_
    filter_upwards [hi] with n hn
    rw [sub_sub_cancel, vertexObservable_probability _ _ _ _ _ (hb n) (he n) (h6 n) hn.1 hn.2]

end Pendulum.Spherical
