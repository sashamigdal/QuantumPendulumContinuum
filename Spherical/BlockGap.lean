module

public import Spherical.PhaseSeparation
public import Spherical.Block
public import Spherical.Midpoint

/-!
# Exponential damping along a biased arc

Every nonconstant mode loses a fixed multiple of δ² of its squared
norm in a step. If a vector lies close to the constants, the phase
between successive steps moves it away from them. Thus every pair
costs a fixed fraction of δ², uniformly for all fields bounded away
from zero. The constants need not be optimal for the envelope in §S38.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

/-- The free step dissipates energy on the orthogonal complement of
the constants. -/
theorem step_energy {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ Real.pi/4) (v : Modes) :
    ‖step δ v‖^2 + gap * δ^2 * ‖v - v 0 • basis 0‖^2 ≤ ‖v‖^2 := by
  refine hasSum_le ?_ ((parseval _).add ((parseval _).mul_left _)) (parseval _)
  intro i
  change ‖step δ v i‖^2 + gap * δ^2 * ‖v i - v 0 * basis 0 i‖^2 ≤ ‖v i‖^2
  rw [step_apply δ hδ hu]
  by_cases hi : i = 0
  · subst i
    simp [basis]
  rw [basis, lp.single_apply_ne _ _ _ hi, mul_zero, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hs : (↑(1:ℕ) : ℝ) * δ ≤ 1 := by push_cast; linarith [Real.pi_le_four]
  have hp := p_cutoff i.sqrt 1 δ hδ hu (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hi)) hs
  norm_num at hp
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v i‖)]

private theorem step_and_phase {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {T : Op} (hT : ‖T‖ ≤ 1) (hfix : T (basis 0) = basis 0)
    {D : Op} (hD : ‖D‖ ≤ 1)
    (hsep : ∀ z w : ℂ, d * ‖z‖ ≤ ‖z • D (basis 0) - w • basis 0‖)
    (v : Modes) :
    d^2 * ‖v‖^2 ≤ 8 * (‖v - v 0 • basis 0‖^2 +
      ‖D (T v) - D (T v) 0 • basis 0‖^2) := by
  let w := D (T v)
  have h₁ := norm_le_norm_sub_add v (v 0 • basis 0)
  rw [norm_smul, basis_norm, mul_one] at h₁
  have h₂ : ‖v 0 • D (basis 0) - w‖ ≤ ‖v - v 0 • basis 0‖ := by
    have h := (contraction hD _).trans (contraction hT (v - v 0 • basis 0))
    rw [map_sub, map_smul, hfix, map_sub, map_smul, norm_sub_rev] at h
    exact h
  have h₃ := (hsep (v 0) (w 0)).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add_left h₂ _))
  have h₄ : d * ‖v‖ ≤ 2 * ‖v - v 0 • basis 0‖ + ‖w - w 0 • basis 0‖ := by
    linarith [mul_le_mul_of_nonneg_left h₁ hd.le,
      mul_le_of_le_one_left (norm_nonneg (v - v 0 • basis 0)) hd']
  change _ ≤ 8 * (‖v - v 0 • basis 0‖^2 + ‖w - w 0 • basis 0‖^2)
  linarith [pow_le_pow_left₀ (by positivity) h₄ 2,
    sq_nonneg (2 * ‖v - v 0 • basis 0‖ - ‖w - w 0 • basis 0‖), sq_nonneg ‖w - w 0 • basis 0‖]

/-- A gap for the unphased step and a separation from the constant
mode for the phase give exponential decay for their product. -/
theorem sandwich_gap {d γ : ℝ} (hγ : 0 ≤ γ) (hd : 0 < d) (hd' : d ≤ 1)
    {T : Op} (hT : ‖T‖ ≤ 1) (hfix : T (basis 0) = basis 0)
    {D : Op} (hD : ‖D‖ ≤ 1)
    (hsep : ∀ z w : ℂ, d * ‖z‖ ≤ ‖z • D (basis 0) - w • basis 0‖)
    (henergy : ∀ v : Modes, ‖T v‖^2 + γ * ‖v - v 0 • basis 0‖^2 ≤ ‖v‖^2) :
    ‖T * D * T‖ ≤ Real.exp (-(d^2 / 16) * γ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  change ‖T (D (T v))‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  have h := step_and_phase hd hd' hT hfix hD hsep v
  have h₁ := mul_le_mul_of_nonneg_left h hγ
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (contraction hD (T v)) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
  linarith only [henergy v, henergy (D (T v)), h₁, h₂]

/-- Uniform pair contraction for an arbitrary positive lower bound a
on the magnitude of the field. -/
theorem pair_gap {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {δ b : ℝ}, 0 < δ → δ ≤ Real.pi / 4 → a ≤ |b| →
      ‖pair δ b‖ ≤ Real.exp (-c * δ^2) := by
  obtain ⟨d, hd, hd', hsep⟩ := phase_separation ha
  have := gap_pos
  refine ⟨gap * d^2 / 16, by positivity, fun {δ b} hδ hu hb => ?_⟩
  have he : pair δ b = phase b * (step δ * phase (2*(-b)) * step δ) * phase b := by
    rw [pair, two_mul, phase_add]
    simp only [mul_assoc]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  rw [phase_norm, mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [phase_norm, one_mul]
  rw [show -(gap * d^2 / 16) * δ^2 = -(d^2 / 16) * (gap * δ^2) by ring]
  have hfix : step δ (basis 0) = basis 0 := by simp [step_basis δ hδ hu]
  exact sandwich_gap (by positivity) hd hd' (step_norm _) hfix (phase_norm _).le
    (hsep (by rwa [abs_neg])) (step_energy hδ hu)

/-- A block of k consecutive pairs supplies exponential decay at scale
k δ² with a constant independent of the field once |b| ≥ a. -/
theorem pair_pow_gap {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {δ b : ℝ}, 0 < δ → δ ≤ Real.pi / 4 → a ≤ |b| →
      ∀ k : ℕ, ‖pair δ b ^ k‖ ≤ Real.exp (-(k : ℝ) * c * δ^2) := by
  obtain ⟨c,hc,h⟩ := pair_gap ha
  refine ⟨c,hc,fun {δ b} hδ hu hb k => ?_⟩
  rw [show -(k:ℝ) * c * δ^2 = k * (-c * δ^2) by ring, Real.exp_natCast_mul]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h hδ hu hb) _)

end Pendulum.Spherical
