module

public import Sphere.Agree
public import Spherical.Identification

/-!
# The comparison targets on the sphere

The `Spherical` library identifies its matrices with operators on L² of the
unit sphere and its finite trace with the weight of the closed walk. By
`Sphere.Agree` the definitions of `Harmonic.lean` are these matrices, so the
same statements hold for the definitions of the comparison targets.

* `cosTheta` and `phase b` are the multiplications by the height and by its
  exponential.
* `step δ` is the average over the circle of angular radius δ.
* `walkTrace` is the weight of the closed walk with turning angle π − δ, and
  the limit of the expectation over open walks as the return kernel
  concentrates.
* The walk on the sphere converges to `heatPair`, uniformly on compact sets
  of the parameters.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Harmonic
open Filter Topology MeasureTheory

/-- The matrices of cos Θ and of the phase in the Challenge are the
multiplications by the height x ↦ ê·x and by exp(i b ê·x/2) on L² of the
sphere, in the basis of harmonics of the `Spherical` library. -/
theorem cosTheta_multiplication (b : ℝ) (f : Spherical.SphereL2) :
    (⇑(Spherical.fourier.symm (cosTheta (Spherical.fourier f))) =ᵐ[Spherical.uniform]
      fun x => (Spherical.height x : ℂ) * f x) ∧
    (⇑(Spherical.fourier.symm (phase b (Spherical.fourier f))) =ᵐ[Spherical.uniform]
      fun x => Complex.exp (Spherical.scale b * Spherical.height x) * f x) := by
  rw [cosTheta_eq_latitude, phase_eq_phase]
  exact Spherical.spherical_multiplication b f

/-- The step of the Challenge is the average over the circle of angular
radius δ about each point. -/
theorem step_averaging {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) (f : Spherical.SphereL2) :
    ⇑(Spherical.fourier.symm (step δ (Spherical.fourier f))) =ᵐ[Spherical.uniform] fun x =>
      ∫ u : Circle, f (Spherical.neighbor x δ u) ∂Spherical.TangentFrame.direction := by
  have e : Spherical.fourier.symm (step δ (Spherical.fourier f)) = Spherical.transport δ f := by
    rw [step_eq hδ hd, ← Spherical.fullStep_eq_step δ ⟨hδ, hd⟩]
    rfl
  rw [e]
  exact (Spherical.spherical_averaging δ ⟨hδ, by linarith [Real.pi_pos]⟩ f).1

/-- Lemmas S38.2–3 for the finite trace of the Challenge: it is the weight of
the closed walk of N steps with turning angle π − δ and the two marks. -/
theorem walkTrace_eq_midpointWalk (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (he : Even (N n)) (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n)
    (hd : 0 < δ n ∧ δ n ≤ Real.pi / 4) :
    walkTrace N m δ h n = Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) (h n) := by
  rw [walkTrace_eq_sphericalTrace N m δ h n hd.1 hd.2]
  exact (Spherical.midpointWalk_trace N m δ h n he hs hm hn hd).symm

/-- The finite trace of the Challenge is the limit of the expectation over
open walks on the sphere as the return kernel concentrates. -/
theorem walkTrace_return_limit (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (he : Even (N n)) (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n)
    (hd : 0 < δ n ∧ δ n ≤ Real.pi / 4) :
    Tendsto (Spherical.midpointExpectation (N n) (m n) (Real.pi - δ n) (h n)) (𝓝[>] (0 : ℝ))
      (𝓝 (walkTrace N m δ h n)) := by
  rw [walkTrace_eq_midpointWalk N m δ h n he hs hm hn hd]
  exact Spherical.midpointExpectation_limit (N n) (m n) _ (h n)
    ⟨by linarith [hd.2, Real.pi_pos], by linarith [hd.1]⟩ hs hm hn

/-- The two-arc limit for the walk on the sphere, with the limit of the
Challenge: the weight of the closed walk, the free weight and their ratio
converge to `heatPair`. -/
theorem sphere_walk_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) (h n)) atTop
      (𝓝 (heatPair x ξ h₀)) ∧
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) 0) atTop
      (𝓝 (heatPair x ξ 0)) ∧
    (∀ᶠ n in atTop, Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) 0 ≠ 0) ∧
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) (h n) /
      Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) 0) atTop
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) := by
  rw [heatPair_eq_heatTrace ξ h₀ hx.le hy.le, heatPair_eq_heatTrace ξ 0 hx.le hy.le]
  exact Spherical.geometric_limit hN he hx hy hξ hm hs hh

/-- The three limits of the `Spherical` library are the limits of the
Challenge: the pairing, the free pairing and their ratio. -/
theorem traceLimits_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ Spherical.bulk) :
    Spherical.traceLimits p =
      (heatPair p.1 p.2.1 p.2.2, heatPair p.1 p.2.1 0,
        heatPair p.1 p.2.1 p.2.2 / heatPair p.1 p.2.1 0) := by
  rw [heatPair_eq_heatTrace _ _ hp.1.le hp.2.1.le, heatPair_eq_heatTrace _ _ hp.1.le hp.2.1.le]
  rfl

/-- The two-arc limit for the walk on the sphere, uniformly on a compact set
of separation fractions, scaled angles and fields: one threshold on N serves
the weight of the closed walk, the free weight and their ratio. -/
theorem sphere_walk_uniform (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K)
    (hk : K ⊆ Spherical.bulk) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N → Even N → ∀ m : ℕ, ∀ δ h : ℝ,
      ((m : ℝ) / N, Real.sqrt N * δ, h) ∈ K →
      (Spherical.walkValues N m (Real.pi - δ) h).2.1 ≠ 0 ∧
        dist (Spherical.walkValues N m (Real.pi - δ) h)
          (heatPair ((m : ℝ) / N) (Real.sqrt N * δ) h,
            heatPair ((m : ℝ) / N) (Real.sqrt N * δ) 0,
            heatPair ((m : ℝ) / N) (Real.sqrt N * δ) h /
              heatPair ((m : ℝ) / N) (Real.sqrt N * δ) 0) < ε := by
  obtain ⟨k, hk'⟩ := Spherical.geometric_uniform K hc hk hε
  refine ⟨k, fun N hN he m δ h hp => ?_⟩
  have h' := hk' N hN he m δ h hp
  rwa [traceLimits_eq (hk hp)] at h'

end Pendulum.Harmonic
end
