module

public import Continuum
public import Sphere.Bridge

/-!
# Proofs of the continuum-limit statements

The operator argument is in Pendulum. The module Continuum supplies the
scaling, the comparison with the heat orbit and the two finite products.
The modules under Spherical and Sphere prove the estimates for the walk in
harmonic coordinates, and Sphere.Bridge states them for the definitions of
the Challenge.
-/

public section

namespace PendulumContinuum
open Pendulum Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Calculus E} {K : ℝ → ℝ → (E →L[ℂ] E)}
  {P R : ℕ → (E →L[ℂ] E)} {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ}
  [Nontrivial E]

/-- The sequential two-arc limit for an even walk, with either parity of
the separation. The four sets of estimates concern the two gauged arcs and
their zero-field counterparts. The conclusions include both trace limits,
eventual nonvanishing of the denominator and the normalized limit. -/
theorem continuum_limit {N m : ℕ → ℕ} {h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀))
    {T : ℕ → (E →L[ℂ] E)} (ht : Mark T) (L R : Gauge E)
    (D₁ : Estimates H K (gaugedPair T L.U L.V) (freePair T) (pairs m)
      δ (field N m δ h) (ξ^2*x) (h₀ / (2*x)))
    (D₂ : Estimates H K (gaugedPair T R.V R.U) (freePair T) (pairs (N-m))
      δ (field N (N-m) δ (-h)) (ξ^2*(1-x)) (-h₀ / (2*(1-x))))
    (F₁ : Estimates H K (freePair T) (freePair T) (pairs m) δ 0 (ξ^2*x) 0)
    (F₂ : Estimates H K (freePair T) (freePair T) (pairs (N-m)) δ 0 (ξ^2*(1-x)) 0)
    (h0 : heatTrace H K x ξ 0 ≠ 0) :
    Tendsto (midpointTrace H N m T L R) atTop (𝓝 (heatTrace H K x ξ h₀)) ∧
    Tendsto (freeTrace H N m T) atTop (𝓝 (heatTrace H K x ξ 0)) ∧
    (∀ᶠ n in atTop, freeTrace H N m T n ≠ 0) ∧
    Tendsto (fun n => midpointTrace H N m T L R n / freeTrace H N m T n)
      atTop (𝓝 (heatTrace H K x ξ h₀ / heatTrace H K x ξ 0)) :=
  Pendulum.continuum_limit hN he hle hx hy hξ hm hs hh ht L R D₁ D₂ F₁ F₂ h0

/-- Conditional form of Theorem S38.5. The input error concerns a single
pair applied to the reference orbit. The conclusion controls the long product. -/
theorem block_limit (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => H.size (P n ^ r n - K b₀ t)) atTop (𝓝 0) :=
  Pendulum.block_limit D ht hd hb clock

/-- For each fixed cutoff L ≥ 2 the high-degree tail is eventually
bounded by the explicit constant of §S38.11 divided by L. -/
theorem arc_tail (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ n in atTop, H.size (P n ^ r n * H.Q L) ≤
      D.M * (D.c * t + 2 / (D.g * (t/4))) / L :=
  Pendulum.arc_tail D ht hd hb clock L hL

end

/-- In the scaling of (S38.13) the complete pairs in an arc of m steps
have limiting heat time ξ²x. An unpaired step changes the fraction by at
most 1/N, so no parity assumption on the arc is needed. -/
theorem arc_scaling {N m : ℕ → ℕ} {δ : ℕ → ℝ} {x ξ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun n => m n / 2) atTop atTop ∧
    Tendsto (fun n => 2 * (((m n / 2 : ℕ) : ℝ) * (δ n)^2)) atTop (𝓝 (ξ^2*x)) :=
  Pendulum.arc_scaling hN hx hξ hm hs

/-- If m/N → x > 0, δ → 0 and h → h₀ as N → ∞, the field tends to h₀/(2x). -/
theorem field_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hd : Tendsto δ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (field N m δ h) atTop (𝓝 (h₀ / (2*x))) :=
  Pendulum.field_limit hN hx hm hd hh

/-! ### The spherical model -/

section Sphere
open Pendulum.Harmonic

/-- The operators of the spherical model exist. For 0 < δ ≤ π/4 the free step
multiplies the harmonics of degree l by P_l(cos δ). The operator cos Θ, the
cut Laplacian and the cutoff act on the coefficients as prescribed. For every
field b and every time s ≥ 0 the exponentials of the cut operators converge
strongly to the heat operator. -/
theorem harmonic_model :
    (∀ δ : ℝ, 0 < δ → δ ≤ Real.pi / 4 → ∀ (v : Modes) (i : ℕ),
      step δ v i = (legendre i.sqrt (Real.cos δ) : ℂ) * v i) ∧
    (∀ (v : Modes) (i : ℕ),
      cosTheta v i = (lower i : ℂ) * v (down i) + (raise i : ℂ) * v (up i)) ∧
    (∀ (n : ℕ) (v : Modes) (i : ℕ), laplaceCut n v i =
      ((min ((i.sqrt : ℝ) * (i.sqrt + 1) / 4) ((n : ℝ) * (n + 1) / 4) : ℝ) : ℂ) * v i) ∧
    (∀ (L : ℕ) (v : Modes) (i : ℕ), highCut L v i = if i < L * L then 0 else v i) ∧
    (∀ b s : ℝ, 0 ≤ s → ∀ v : Modes, Tendsto
      (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop
      (𝓝 (heat b s v))) :=
  Pendulum.Harmonic.harmonic_model

/-- A weaker norm estimate sufficient for convergence. The coefficient
and pointwise inequality of S38.22 are proved separately in SphereTransfers. For |b| ≤ B and 0 < δ ≤ π/4 the gauged pair differs from
the free pair by at most (4B + 11B² + 14B³ + 13B⁴) δ² in the operator norm. -/
theorem sphere_pair_bound {b B δ : ℝ} (hb : |b| ≤ B) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    ‖pair b δ - step δ ^ 2‖ ≤ (4 * B + 11 * B ^ 2 + 14 * B ^ 3 + 13 * B ^ 4) * δ ^ 2 :=
  Pendulum.Harmonic.sphere_pair_bound hb hδ hd

/-- The analytic inputs of §§S38.6–11 for the spherical model. The
Hilbert–Schmidt class, its norm, the harmonics, the cutoffs and the trace
pairing form a `Calculus`. The gauged pairs satisfy `Estimates` against the
free pairs whenever the step tends to zero through positive values, the
fields converge and twice the pair count times δ² tends to a positive time. -/
theorem sphere_estimates {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    ∃ H : Calculus Modes, H.S = HS ∧ H.size = hsNorm ∧ H.e = basis ∧ H.Q = highCut ∧
      H.count = (fun L => L * L) ∧ H.form = trace2 ∧
      Nonempty (Estimates H heat (fun n => pair (b n) (δ n)) (fun n => step (δ n) ^ 2)
        r δ b t b₀) :=
  Pendulum.Harmonic.sphere_estimates ht hpos hd hb clock

/-- Theorem S38.5 for the spherical model, with no analytic hypothesis. The
product of r gauged pairs converges to the heat operator in the
Hilbert–Schmidt norm. -/
theorem sphere_block_limit {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    Tendsto (fun n => hsNorm (pair (b n) (δ n) ^ r n - heat b₀ t)) atTop (𝓝 0) :=
  Pendulum.Harmonic.sphere_block_limit ht hpos hd hb clock

/-- Theorem S38.4 for the spherical model, with no analytic hypothesis. Both
traces converge, the free trace is eventually nonzero and the normalized
trace converges. Either parity of the separation is allowed. -/
theorem sphere_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (walkTrace N m δ h) atTop (𝓝 (heatPair x ξ h₀)) ∧
    Tendsto (freeWalkTrace N m δ) atTop (𝓝 (heatPair x ξ 0)) ∧
    (∀ᶠ n in atTop, freeWalkTrace N m δ n ≠ 0) ∧
    Tendsto (fun n => walkTrace N m δ h n / freeWalkTrace N m δ n) atTop
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) :=
  Pendulum.Harmonic.sphere_limit hN he hle hx hy hξ hm hs hh

/-- The limiting free pairing is the sum of exp(−ξ² l(l+1)/4) over the
harmonics. The degree l occurs 2l + 1 times. -/
theorem free_pairing {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatPair x ξ 0 =
      ((∑' i : ℕ, Real.exp (-(ξ ^ 2 * ((i.sqrt : ℝ) * (i.sqrt + 1) / 4))) : ℝ) : ℂ) :=
  Pendulum.Harmonic.free_pairing hx hy hξ

end Sphere

end PendulumContinuum
