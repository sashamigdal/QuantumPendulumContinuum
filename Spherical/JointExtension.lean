module

public import Spherical.JointDensity

/-!
# Passing from products to joint observables

The regularized functionals have a common norm bound for all sufficiently
small return times. Convergence on single products extends by linearity to
their span. A uniform approximation then gives the Cauchy criterion on
every continuous observable.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

private theorem span_convergence {N : ℕ} (T : ℝ → C(Polygon N,ℂ) →L[ℂ] ℂ)
    (hp : ∀ f : Fin N → C(Point,ℂ), ∃ z, Tendsto (fun s => T s (jointProduct f))
      (𝓝[>] 0) (𝓝 z)) (G : C(Polygon N,ℂ))
    (hg : G ∈ Submodule.span ℂ (Set.range jointProduct)) :
    ∃ z, Tendsto (fun s => T s G) (𝓝[>] 0) (𝓝 z) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,rfl⟩ := hx
    exact hp f
  | zero => exact ⟨0, by simpa only [map_zero] using
      (tendsto_const_nhds (x := (0:ℂ)) (f := 𝓝[>] (0:ℝ)))⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by simpa only [map_add] using ha.add hb⟩
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩

theorem joint_extension {N : ℕ} (T : ℝ → C(Polygon N,ℂ) →L[ℂ] ℂ)
    (hp : ∀ f : Fin N → C(Point,ℂ), ∃ z, Tendsto (fun s => T s (jointProduct f))
      (𝓝[>] 0) (𝓝 z)) (M : ℝ) (hm : 0 < M)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ G, ‖T s G‖ ≤ ‖G‖ * M)
    (F : C(Polygon N,ℂ)) :
    ∃ z, Tendsto (fun s => T s F) (𝓝[>] 0) (𝓝 z) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  obtain ⟨G,hg,hfg⟩ := Metric.mem_closure_iff.mp (dense_jointProducts N F)
    (ε/4/M) (by positivity)
  obtain ⟨z,hz⟩ := span_convergence T hp G hg
  have hclose : ∀ᶠ s in 𝓝[>] (0:ℝ), dist (T s F) z < ε/2 := by
    filter_upwards [hb, hz.eventually (Metric.ball_mem_nhds z (show 0 < ε/4 by positivity))]
      with s hbs hgz
    have hfg' : dist (T s F) (T s G) < ε/4 := by
      rw [dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at hfg
      exact lt_of_le_of_lt (hbs _) ((lt_div_iff₀ hm).mp hfg)
    have : dist (T s G) z < ε/4 := hgz
    exact lt_of_le_of_lt (dist_triangle _ (T s G) _) (by linarith)
  refine ⟨Metric.ball z (ε/2), hclose, ?_⟩
  intro x hx y hy
  have hx' : dist x z < ε/2 := hx
  have hy' : dist y z < ε/2 := hy
  exact lt_of_le_of_lt (dist_triangle_right x y z) (by linarith)

end Pendulum.Spherical
