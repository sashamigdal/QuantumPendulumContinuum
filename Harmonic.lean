module

public import Continuum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# The spherical walk in harmonic coordinates

The definitions of this file are the statement of the spherical model:
the free step, the phase, the gauged pair, the heat operators and the
traces. An operator is given by its action on the coefficients, and a limit by
its defining property. That these operators exist and are bounded is part
of what is proved.

Numerals above one are written as casts of natural numbers. A definition
then contains no proof term and elaborates to the same term in every file.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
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
