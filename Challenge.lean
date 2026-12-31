module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuum limit of two arcs of an even spherical walk

Let N tend to infinity through even lengths, with m/N → x in (0,1),
√N δ → ξ > 0 and source tending to h₀. Under the estimates below the
midpoint trace tends to the pairing at times ξ²x and ξ²(1−x) and fields
h₀/(2x) and −h₀/(2(1−x)). The free trace tends to the zero-field pairing,
assumed nonzero. The ratio of the traces tends to the ratio of the pairings.

The finite products include both possible parities of m. The source is
Theorem S38.4, with the analytic inputs of §§S38.11 and S38.17. The spherical
realization of the operators and the finite walk identities are external.
-/

@[expose] public section
noncomputable section
namespace Pendulum
open Filter Topology

/-- The inequalities and identities used for the trace argument. In the
spherical model S denotes Hilbert–Schmidt membership, size is its norm on
that class, Q L retains degrees ≥ L, and form A B is Tr(A B). These
interpretations are supplied analytically in §§S38.1 and S38.17. -/
structure Calculus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  S : (E →L[ℂ] E) → Prop
  size : (E →L[ℂ] E) → ℝ
  e : ℕ → E
  Q : ℕ → (E →L[ℂ] E)
  count : ℕ → ℕ
  form : (E →L[ℂ] E) → (E →L[ℂ] E) → ℂ
  pos : ∀ A, 0 ≤ size A
  cut : ∀ L, ‖Q L‖ ≤ 1
  closedSub : ∀ {A B}, S A → S B → S (A-B)
  left : ∀ {A}, S A → ∀ X, S (X*A)
  right : ∀ {A}, S A → ∀ X, S (A*X)
  leftBound : ∀ {A}, S A → ∀ X, size (X*A) ≤ ‖X‖ * size A
  rightBound : ∀ {A}, S A → ∀ X, size (A*X) ≤ size A * ‖X‖
  split : ∀ {A B}, S A → S B → ∀ L, size (A-B) ≤
    (∑ i ∈ Finset.range (count L), ‖A (e i) - B (e i)‖) + size (A*Q L) + size (B*Q L)
  vanish : ∀ {A}, S A → Tendsto (fun L => size (A*Q L)) atTop (𝓝 0)
  subL : ∀ {A B C}, S A → S B → S C → form (A-B) C = form A C - form B C
  subR : ∀ {A B C}, S A → S B → S C → form A (B-C) = form A B - form A C
  schwarz : ∀ {A B}, S A → S B → ‖form A B‖ ≤ size A * size B

/-- Both factors are eventually contractive, with U ∘ V = id eventually.
The inner factor V converges on each fixed vector. -/
structure Gauge (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  U : ℕ → (E →L[ℂ] E)
  V : ℕ → (E →L[ℂ] E)
  outer : ∀ᶠ n in atTop, ‖U n‖ ≤ 1
  inner : ∀ᶠ n in atTop, ‖V n‖ ≤ 1
  inverse : ∀ᶠ n in atTop, ∀ x, U n (V n x) = x
  limit : ∀ x, ∃ y, Tendsto (fun n => V n x) atTop (𝓝 y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Eventually contractive operators tending strongly to the identity. -/
structure Mark (X : ℕ → (E →L[ℂ] E)) : Prop where
  bound : ∀ᶠ n in atTop, ‖X n‖ ≤ 1
  strong : ∀ x : E, Tendsto (fun n => X n x) atTop (𝓝 x)

/-- When even n = true there are no spare steps. Otherwise apply the pair L n * R n. -/
def atJoin (even : ℕ → Bool) (L R : ℕ → (E →L[ℂ] E)) (n : ℕ) : (E →L[ℂ] E) :=
  if even n then 1 else L n * R n

/-- One free step with the two phase factors of a gauge. -/
def spare (T : ℕ → (E →L[ℂ] E)) (G : Gauge E) (n : ℕ) := G.U n * T n * G.V n

/-- Field on an arc of m steps. Use the opposite source sign for the second arc. -/
def field (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n * (N n : ℝ) / (2 * Real.cos (δ n / 2) * (m n : ℝ))

/-- Inputs to the short proof of (S38.15) in §S38.11. For each test vector,
the same reference orbit is sampled for every n. Only continuity at the
final time is required. The last field bounds the defect of a single pair. -/
structure Estimates (H : Calculus E) (K : ℝ → ℝ → (E →L[ℂ] E))
    (P R : ℕ → (E →L[ℂ] E)) (r : ℕ → ℕ) (δ b : ℕ → ℝ) (t b₀ : ℝ) where
  c : ℝ
  g : ℝ
  M : ℝ
  hc : 0 ≤ c
  hg : 0 < g
  hM : 0 ≤ M
  pair : ∀ᶠ n in atTop, ‖P n‖ ≤ 1 ∧ ‖R n‖ ≤ 1 ∧ ‖P n - R n‖ ≤ c * (δ n)^2
  free : ∀ L : ℕ, 2 ≤ L → ∀ᶠ n in atTop, ∃ u : ℝ, 0 ≤ u ∧
    u ≤ 1 - g * (L:ℝ)^2 * (δ n)^2 ∧ ∀ k : ℕ, ‖R n ^ k * H.Q L‖ ≤ u^k
  smoothing : ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
    H.S (P n ^ j) ∧ H.size (P n ^ j) ≤ M
  heat : H.S (K b₀ t)
  initial : ∀ i, K b₀ 0 (H.e i) = H.e i
  continuous : ∀ i, ContinuousAt (fun s => K b₀ s (H.e i)) t
  localError : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : ℕ, j < r n →
    ‖P n (K b₀ (2 * ((j:ℝ) * (δ n)^2)) (H.e i)) -
      K b₀ (2 * (((j+1 : ℕ) : ℝ) * (δ n)^2)) (H.e i)‖ ≤
        C * (δ n)^2 * ((δ n)^2 + |b n - b₀|)

/-- The number of complete two-step blocks on the indicated arc. -/
def pairs (m : ℕ → ℕ) (n : ℕ) := m n / 2

/-- Two free steps in the slow directions. -/
def freePair (T : ℕ → (E →L[ℂ] E)) (n : ℕ) := (T n)^2

/-- The gauged pair in (S38.10), written as the product of two steps.
In the application U is the half-phase multiplier and V its inverse. -/
def gaugedPair (T U V : ℕ → (E →L[ℂ] E)) (n : ℕ) := (U n * T n * V n) * (V n * T n * U n)

/-- The finite midpoint trace in (S38.11)–(S38.12). The second gauge is
oriented for its spare step, so its factors reverse roles in the second pair. -/
def midpointTrace (H : Calculus E) (N m : ℕ → ℕ) (T : ℕ → (E →L[ℂ] E))
    (L R : Gauge E) (n : ℕ) : ℂ :=
  H.form (gaugedPair T L.U L.V n ^ pairs m n)
    (atJoin (fun i => decide (m i % 2 = 0)) (spare T L) (spare T R) n *
      gaugedPair T R.V R.U n ^ pairs (N - m) n)

/-- Split the free trace after the complete pairs of the first arc. -/
def freeTrace (H : Calculus E) (N m : ℕ → ℕ) (T : ℕ → (E →L[ℂ] E)) (n : ℕ) : ℂ :=
  H.form (T n ^ (2 * pairs m n)) (T n ^ (N n - 2 * pairs m n))

/-- The two limiting heat operators in (S38.14), paired in arc order.
The zero-field value gives the limiting normalization. -/
def heatTrace (H : Calculus E) (K : ℝ → ℝ → (E →L[ℂ] E)) (x ξ h₀ : ℝ) : ℂ :=
  H.form (K (h₀ / (2*x)) (ξ^2*x)) (K (-h₀ / (2*(1-x))) (ξ^2*(1-x)))

end Pendulum
end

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
      atTop (𝓝 (heatTrace H K x ξ h₀ / heatTrace H K x ξ 0)) := by sorry

/-- Conditional form of Theorem S38.5. The input error concerns a single
pair applied to the reference orbit. The conclusion controls the long product. -/
theorem block_limit (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => H.size (P n ^ r n - K b₀ t)) atTop (𝓝 0) := by sorry

/-- For each fixed cutoff L ≥ 2 the high-degree tail is eventually
bounded by the explicit constant of §S38.11 divided by L. -/
theorem arc_tail (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ n in atTop, H.size (P n ^ r n * H.Q L) ≤
      D.M * (D.c * t + 2 / (D.g * (t/4))) / L := by sorry

end

/-- In the scaling of (S38.13) the complete pairs in an arc of m steps
have limiting heat time ξ²x. An unpaired step changes the fraction by at
most 1/N, so no parity assumption on the arc is needed. -/
theorem arc_scaling {N m : ℕ → ℕ} {δ : ℕ → ℝ} {x ξ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun n => m n / 2) atTop atTop ∧
    Tendsto (fun n => 2 * (((m n / 2 : ℕ) : ℝ) * (δ n)^2)) atTop (𝓝 (ξ^2*x)) := by sorry

/-- If m/N → x > 0, δ → 0 and h → h₀ as N → ∞, the field tends to h₀/(2x). -/
theorem field_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hd : Tendsto δ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (field N m δ h) atTop (𝓝 (h₀ / (2*x))) := by sorry

end PendulumContinuum
