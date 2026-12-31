module

public import Spherical.Block
public import Spherical.Trace

/-!
# The two-arc trace theorem in harmonic coordinates

There are no operator or heat-kernel hypotheses. The assumptions describe
only the lengths, parity and scaling in Supplement (S38.13).
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem rotor_arcs : RotorArcs rotor := by
  intro δ b r t b₀ ht hd hp hb clock
  exact ⟨rotorArc ht hd hp hb clock, rfl, rfl, rfl⟩

/-- The denominator is the free spherical heat trace. Its first term is one. -/
theorem normalization {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatTrace calculus rotor x ξ 0 =
      ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (ξ^2) l : ℝ) : ℂ) ∧
    1 ≤ (heatTrace calculus rotor x ξ 0).re := by
  have he := heatTrace_zero_series rotor rotor_zero hx hy hξ
  exact ⟨he, by rw [he, Complex.ofReal_re]; exact free_trace_ge_one (by positivity)⟩

/-- The sequential continuum limit of the two-arc operator trace.
Both parities of the separation are allowed. The limiting field h₀
is any real number. No spectral cutoff is taken as input. -/
theorem continuum_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (sphericalTrace N m δ h) atTop (𝓝 (heatTrace calculus rotor x ξ h₀)) ∧
    Tendsto (freeTrace calculus N m (fun n => step (δ n))) atTop
      (𝓝 (heatTrace calculus rotor x ξ 0)) ∧
    (∀ᶠ n in atTop, freeTrace calculus N m (fun i => step (δ i)) n ≠ 0) ∧
    Tendsto (fun n => sphericalTrace N m δ h n / freeTrace calculus N m (fun i => step (δ i)) n)
      atTop (𝓝 (heatTrace calculus rotor x ξ h₀ / heatTrace calculus rotor x ξ 0)) :=
  trace_of_arcs rotor rotor_zero rotor_arcs hN he hle hx hy hξ hm hs hh

end Pendulum.Spherical
