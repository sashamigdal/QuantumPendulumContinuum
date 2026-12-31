module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# Continuum limit of two arcs of an even spherical walk

Let N tend to infinity through even lengths, with m/N → x in (0,1),
√N δ → ξ > 0 and source tending to h₀. Under the estimates below the
midpoint trace tends to the pairing at times ξ²x and ξ²(1−x) and fields
h₀/(2x) and −h₀/(2(1−x)). The free trace tends to the zero-field pairing,
assumed nonzero. The ratio of the traces tends to the ratio of the pairings.

The finite products include both possible parities of m. The source is
Theorem S38.4, with the analytic inputs of §§S38.11 and S38.17.

The last six statements concern the spherical walk in harmonic coordinates.
There the estimates are proved, and the limit holds with no analytic
hypothesis. Sphere.Agree, Sphere.OnSphere and SphereTransfers prove the
identifications on the sphere and the finite walk identities separately.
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

namespace Pendulum.Harmonic
open Filter Topology
open scoped ENNReal

/-- The exponent two of the space of square summable sequences is at least one. -/
instance modesExponent : Fact ((1 : ℝ≥0∞) ≤ ((2 : ℕ) : ℝ≥0∞)) :=
  ⟨Nat.one_le_cast.mpr one_le_two⟩

/-- Coefficients of a function on the sphere in an orthonormal basis of
spherical harmonics whose axis is the direction of the field. The harmonic
with index i has degree l = ⌊√i⌋ and order m = i − l² − l. Thus the degrees
below L occupy the first L² places. -/
abbrev Modes := lp (fun _ : ℕ => ℂ) ((2 : ℕ) : ℝ≥0∞)

/-- The harmonic with index i. -/
def basis (i : ℕ) : Modes := lp.single ((2 : ℕ) : ℝ≥0∞) i 1

open Classical in
/-- The bounded operator that acts on the coefficients in the prescribed
way. It is zero if no bounded operator does so. -/
def ofCoord (F : Modes → ℕ → ℂ) : Modes →L[ℂ] Modes :=
  if h : ∃ A : Modes →L[ℂ] Modes, ∀ v i, A v i = F v i then h.choose else 0

/-- The Legendre polynomial of degree l at the point c, by the recurrence
(l + 2) P_{l+2} = (2l + 3) c P_{l+1} − (l + 1) P_l. -/
def legendre : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => c
  | l + 2, c =>
    (((2 * l + 3 : ℕ) : ℝ) * c * legendre (l + 1) c - ((l + 1 : ℕ) : ℝ) * legendre l c) /
      ((l + 2 : ℕ) : ℝ)

/-- One free step of the angle δ in the slow directions. It multiplies the
harmonics of degree l by P_l(cos δ). -/
def step (δ : ℝ) : Modes →L[ℂ] Modes :=
  ofCoord fun v i => (legendre i.sqrt (Real.cos δ) : ℂ) * v i

/-- The harmonic of the same order and of the next degree. -/
def up (i : ℕ) : ℕ := i + 2 * i.sqrt + 2

/-- The harmonic of the same order and of the previous degree, if there is one. -/
def down (i : ℕ) : ℕ := i - 2 * i.sqrt

/-- The matrix element of cos Θ between the harmonic i, of degree l and
order m, and the harmonic `up i`. Its square is ((l+1)² − m²)/((2l+1)(2l+3)). -/
def raise (i : ℕ) : ℝ :=
  Real.sqrt ((((i - i.sqrt ^ 2 + 1) * ((i.sqrt + 1) ^ 2 - i) : ℕ) : ℝ) /
    (((2 * i.sqrt + 1) * (2 * i.sqrt + 3) : ℕ) : ℝ))

/-- The matrix element of cos Θ between the harmonic j, of degree l and
order m, and the harmonic `down j`. Its square is (l² − m²)/((2l−1)(2l+1)).
It vanishes if the previous degree does not contain the order m. -/
def lower (j : ℕ) : ℝ :=
  Real.sqrt ((((j - j.sqrt ^ 2) * (j.sqrt ^ 2 + 2 * j.sqrt - j) : ℕ) : ℝ) /
    (((2 * j.sqrt - 1) * (2 * j.sqrt + 1) : ℕ) : ℝ))

/-- Multiplication by cos Θ, where Θ is the polar angle from the axis of the field. -/
def cosTheta : Modes →L[ℂ] Modes :=
  ofCoord fun v i => (lower i : ℂ) * v (down i) + (raise i : ℂ) * v (up i)

/-- The phase factor exp(i b cos Θ / 2). -/
def phase (b : ℝ) : Modes →L[ℂ] Modes :=
  NormedSpace.exp ((Complex.I * ((b / ((2 : ℕ) : ℝ) : ℝ) : ℂ)) • cosTheta)

/-- The pair of steps in the gauge of the field b, as in (S38.10). -/
def pair (b δ : ℝ) : Modes →L[ℂ] Modes :=
  (phase b * step δ * phase (-b)) * (phase (-b) * step δ * phase b)

/-- The operator −Δ/4 with its eigenvalue l(l+1)/4 replaced above the degree n
by the value at n. -/
def laplaceCut (n : ℕ) : Modes →L[ℂ] Modes :=
  ofCoord fun v i =>
    ((min (((i.sqrt * (i.sqrt + 1) : ℕ) : ℝ) / ((4 : ℕ) : ℝ))
      (((n * (n + 1) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) : ℝ) : ℂ) * v i

/-- The potential (b²/16) sin² Θ. -/
def potential (b : ℝ) : Modes →L[ℂ] Modes :=
  ((b ^ 2 / ((16 : ℕ) : ℝ) : ℝ) : ℂ) • (1 - cosTheta * cosTheta)

open Classical in
/-- The heat operator exp(−s H_b) of H_b = −Δ/4 + (b²/16) sin² Θ, as the
strong limit of the exponentials of the cut operators. It is zero if this
limit does not exist. -/
def heat (b s : ℝ) : Modes →L[ℂ] Modes :=
  if h : ∃ K : Modes →L[ℂ] Modes, ∀ v : Modes, Tendsto
      (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop (𝓝 (K v))
  then h.choose else 0

/-- The Hilbert–Schmidt class: the images of the harmonics are square summable. -/
def HS (A : Modes →L[ℂ] Modes) : Prop := Summable fun i => ‖A (basis i)‖ ^ 2

/-- The Hilbert–Schmidt norm. -/
def hsNorm (A : Modes →L[ℂ] Modes) : ℝ := Real.sqrt (∑' i, ‖A (basis i)‖ ^ 2)

/-- The projection onto the harmonics of the degrees at least L. -/
def highCut (L : ℕ) : Modes →L[ℂ] Modes :=
  ofCoord fun v i => if i < L * L then 0 else v i

/-- The trace of the product AB in the basis of the harmonics. -/
def trace2 (A B : Modes →L[ℂ] Modes) : ℂ := ∑' i, (A (B (basis i))) i

/-- The trace of the walk of N steps with two marks m steps apart, split at
the marks as in (S38.11)–(S38.12). The field is h N/(2m cos(δ/2)) on the
first arc and −h N/(2(N−m) cos(δ/2)) on the second one. For odd m each arc
leaves one step, and these two steps form the join. -/
def walkTrace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) : ℂ :=
  trace2 (pair (field N m δ h n) (δ n) ^ (m n / 2))
    ((if m n % 2 = 0 then 1 else
        (phase (field N m δ h n) * step (δ n) * phase (-field N m δ h n)) *
          (phase (-field N (N - m) δ (-h) n) * step (δ n) *
            phase (field N (N - m) δ (-h) n))) *
      pair (field N (N - m) δ (-h) n) (δ n) ^ ((N n - m n) / 2))

/-- The trace of the free walk of N steps, split in the same way. -/
def freeWalkTrace (N m : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) : ℂ :=
  trace2 (step (δ n) ^ (2 * (m n / 2))) (step (δ n) ^ (N n - 2 * (m n / 2)))

/-- The pairing Tr[K(h/(2x), ξ²x) K(−h/(2(1−x)), ξ²(1−x))] of the two limiting
heat operators, as in (S38.14). -/
def heatPair (x ξ h₀ : ℝ) : ℂ :=
  trace2 (heat (h₀ / (((2 : ℕ) : ℝ) * x)) (ξ ^ 2 * x))
    (heat (-h₀ / (((2 : ℕ) : ℝ) * (1 - x))) (ξ ^ 2 * (1 - x)))

end Pendulum.Harmonic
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
      (𝓝 (heat b s v))) := by sorry

/-- A weaker norm estimate sufficient for convergence. The coefficient
and pointwise inequality of S38.22 are proved separately in SphereTransfers. For |b| ≤ B and 0 < δ ≤ π/4 the gauged pair differs from
the free pair by at most (4B + 11B² + 14B³ + 13B⁴) δ² in the operator norm. -/
theorem sphere_pair_bound {b B δ : ℝ} (hb : |b| ≤ B) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    ‖pair b δ - step δ ^ 2‖ ≤ (4 * B + 11 * B ^ 2 + 14 * B ^ 3 + 13 * B ^ 4) * δ ^ 2 := by sorry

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
        r δ b t b₀) := by sorry

/-- Theorem S38.5 for the spherical model, with no analytic hypothesis. The
product of r gauged pairs converges to the heat operator in the
Hilbert–Schmidt norm. -/
theorem sphere_block_limit {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    Tendsto (fun n => hsNorm (pair (b n) (δ n) ^ r n - heat b₀ t)) atTop (𝓝 0) := by sorry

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
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) := by sorry

/-- The limiting free pairing is the sum of exp(−ξ² l(l+1)/4) over the
harmonics. The degree l occurs 2l + 1 times. -/
theorem free_pairing {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatPair x ξ 0 =
      ((∑' i : ℕ, Real.exp (-(ξ ^ 2 * ((i.sqrt : ℝ) * (i.sqrt + 1) / 4))) : ℝ) : ℂ) := by sorry

end Sphere

end PendulumContinuum
