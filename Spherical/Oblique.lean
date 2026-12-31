module

public import Spherical.Step
public import Spherical.Layers
public import Spherical.Ideal
import Mathlib.Analysis.PSeries

/-!
# Three spherical steps are Hilbert–Schmidt

For any fixed angle strictly between zero and π the absolute multipliers
have a decreasing majorant of order (l+1)^(-1/2). Its cube is summable
over the degree. The finite-section estimates account for the 2l+1 modes
at each degree, even with arbitrary bounded factors between the steps.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

/-- The free step throughout the open angular interval, extended by the
identity outside that interval. -/
def fullStep (β : ℝ) : Op :=
  if h : 0 < β ∧ β < Real.pi then
    diag (fun l => p l β) (fun l => (p_oblique β h l).1)
  else 1

theorem fullStep_norm (β : ℝ) : ‖fullStep β‖ ≤ 1 := by
  unfold fullStep
  split
  · exact diag_norm _ _
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)

theorem fullStep_apply (β : ℝ) (h : 0 < β ∧ β < Real.pi) (x : Modes) (i : ℕ) :
    fullStep β x i = (p i.sqrt β : ℂ) * x i := by
  rw [fullStep, dite_eq_left h, diag_apply]

theorem fullStep_eq_step (δ : ℝ) (h : 0 < δ ∧ δ ≤ Real.pi/4) : fullStep δ = step δ := by
  have hh : 0 < δ ∧ δ < Real.pi := ⟨h.1, by linarith [h.2]⟩
  rw [fullStep, step, dite_eq_left hh, dite_eq_left h]

private def obliqueProfile (c : ℝ) (hc : 0 < c) : Envelope where
  d l := min 1 (c / Real.sqrt ((l:ℝ) + 1))
  pos _ := by positivity
  unit _ := min_le_left _ _
  decr := by
    intro l m hl
    dsimp
    gcongr

private theorem profile_cube (c : ℝ) (hc : 0 < c) :
    Summable (fun l => (obliqueProfile c hc).d l ^ 3) := by
  have hs : Summable (fun l : ℕ => 1 / (l:ℝ) ^ (3/2:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hs' := ((summable_nat_add_iff 1).mpr hs).mul_left (c^3)
  refine Summable.of_nonneg_of_le (fun l => pow_nonneg ((obliqueProfile c hc).pos l).le _) ?_ hs'
  intro l
  calc
    _ ≤ (c / Real.sqrt ((l:ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ ((obliqueProfile c hc).pos l).le (min_le_right _ _) 3
    _ = _ := by
      rw [Nat.cast_succ, div_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast (by positivity), show (1/2:ℝ) * ↑(3:ℕ) = 3/2 by norm_num]
      ring

private theorem oblique_bound (β : ℝ) (h : 0 < β ∧ β < Real.pi) (l : ℕ) :
    |p l β| ≤ min 1 (Real.sqrt (1 + 16 / Real.sin β) / Real.sqrt ((l:ℝ) + 1)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  obtain ⟨h₁, h₂⟩ := p_oblique β h l
  refine le_min h₁ ?_
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hl : (l:ℝ) * p l β ^ 2 ≤ 16 / Real.sin β := (le_div_iff₀ hs).mpr (by linarith)
  nlinarith [abs_le.mp h₁]

private theorem fullStep_factor (β : ℝ) (h : 0 < β ∧ β < Real.pi) :
    ∃ (D : Envelope) (V : Op), Summable (fun l => D.d l ^ 3) ∧ ‖V‖ ≤ 1 ∧
      fullStep β = D.clip 0 * V := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  let c := Real.sqrt (1 + 16 / Real.sin β)
  have hc : 0 < c := by unfold c; positivity
  let D := obliqueProfile c hc
  have hd (l : ℕ) : |p l β / D.d l| ≤ 1 := by
    rw [abs_div, abs_of_pos (D.pos l), div_le_one (D.pos l)]
    exact oblique_bound β h l
  refine ⟨D, diag _ hd, profile_cube c hc, diag_norm _ _, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change fullStep β x i = D.clip 0 (diag _ hd x) i
  simp only [fullStep_apply β h, Envelope.clip, diag_apply, zero_max, Complex.ofReal_div]
  rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (D.pos i.sqrt).ne')]

private theorem fullStep_hs_contractions (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (X Y Z : Op) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hz : ‖Z‖ ≤ 1) :
    HS (X * fullStep β * Y * fullStep β * Z * fullStep β) := by
  obtain ⟨D, V, hs, hv, he⟩ := fullStep_factor β h
  have h₁ := D.tests_right (D.tests_clip (D.tests_zero hx)) hv
  have h₂ := D.tests_right (D.tests_clip (D.tests_right h₁ hy)) hv
  have h₃ := D.tests_right (D.tests_clip (D.tests_right h₂ hz)) hv
  simp only [he, ← mul_assoc]
  exact (D.tests_hs h₃ (fun n =>
    hs.sum_le_tsum (range n) (fun l _ => pow_nonneg (D.pos l).le 3))).1

private theorem rescale_op (X : Op) : ∃ (a : ℂ) (A : Op), ‖A‖ ≤ 1 ∧ X = a • A := by
  by_cases hx : X = 0
  · exact ⟨0, 0, by simp, by simp [hx]⟩
  exact ⟨‖X‖, (‖X‖:ℂ)⁻¹ • X, (norm_smul_inv_norm hx).le,
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)) _).symm⟩

/-- Three steps suffice for a Hilbert–Schmidt factor, with no norm
restriction on the intervening operators. -/
theorem fullStep_hs (β : ℝ) (h : 0 < β ∧ β < Real.pi) (X Y Z : Op) :
    HS (X * fullStep β * Y * fullStep β * Z * fullStep β) := by
  obtain ⟨a, A, ha, rfl⟩ := rescale_op X
  obtain ⟨b, B, hb, rfl⟩ := rescale_op Y
  obtain ⟨c, C, hc, rfl⟩ := rescale_op Z
  have hs := fullStep_hs_contractions β h A B C ha hb hc
  simpa only [smul_mul_assoc, mul_smul_comm, one_mul] using
    (((hs.left (c • (1:Op))).left (b • (1:Op))).left (a • (1:Op)))

end Pendulum.Spherical
