module

public import Continuum

/-!
# Proofs of the continuum-limit statements

The operator argument is in Pendulum. The module Continuum supplies the
scaling, the comparison with the heat orbit and the two finite products.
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

/-- For each fixed cutoff, the high-degree tail is eventually bounded
by the explicit constant of §S38.11 divided by L. -/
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

/-- As the arc fraction tends to x > 0 and the step shrinks, its field tends to h₀/(2x). -/
theorem field_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hd : Tendsto δ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (field N m δ h) atTop (𝓝 (h₀ / (2*x))) :=
  Pendulum.field_limit hN hx hm hd hh

end PendulumContinuum
