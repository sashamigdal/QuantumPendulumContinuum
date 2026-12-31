module

public import Spherical.Modes

/-!
# Products of spectral multipliers with arbitrary contractions

A positive decreasing envelope d factors out of each free step. Lowering
the largest remaining value d(h) to d(h+1) subtracts a scalar multiple of
the projection of rank (h+1)². Test on finitely many columns, stopping the
decomposition at the current Hilbert–Schmidt bound on those columns.
The triangle inequality then gives the sum of d(l)^k over degrees.

This argument for the smoothing needed in §S38.11 does not require
positivity of an integral kernel or Schatten interpolation.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

structure Envelope where
  d : ℕ → ℝ
  pos : ∀ l, 0 < d l
  unit : ∀ l, d l ≤ 1
  decr : Antitone d

namespace Envelope
variable (D : Envelope)

def clip (h : ℕ) : Op :=
  diag (fun l => D.d (max h l)) (fun _ => (abs_of_pos (D.pos _)).le.trans (D.unit _))

theorem clip_step (h : ℕ) :
    D.clip h = D.clip (h+1) + ((D.d h - D.d (h+1) : ℝ) : ℂ) • lowModes (h+1) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change D.clip h v i = D.clip (h+1) v i + ↑(D.d h - D.d (h+1)) * lowModes (h+1) v i
  simp only [clip, diag_apply, lowModes_apply, ← Nat.sqrt_lt]
  split
  next hi =>
    rw [max_eq_left (by omega), max_eq_left (by omega), Complex.ofReal_sub]
    ring
  next hi =>
    rw [max_eq_right (by omega), max_eq_right (by omega)]
    ring

theorem clip_factor (N : ℕ) :
    ∃ V : Op, ‖V‖ ≤ 1 ∧ D.clip N = (D.d N : ℂ) • V := by
  have hp := D.pos N
  have hr (l : ℕ) : |D.d (max N l) / D.d N| ≤ 1 := by
    rw [abs_of_pos (div_pos (D.pos _) hp), div_le_one hp]
    exact D.decr (le_max_left _ _)
  refine ⟨diag _ hr, diag_norm _ _, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change D.clip N v i = (D.d N : ℂ) * diag _ hr v i
  simp only [clip, diag_apply, Complex.ofReal_div]
  rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (D.d N : ℂ) ≠ 0)]

/-- The right test X may contain all later steps and phase multipliers. -/
def Tests (k : ℕ) (A : Op) : Prop :=
  ∀ (n N : ℕ) (X : Op), ‖X‖ ≤ 1 → sectionNorm n X ≤ N →
    sectionNorm n (A * X) ≤ ∑ l ∈ range N, D.d l ^ k

theorem tests_zero {A : Op} (ha : ‖A‖ ≤ 1) : D.Tests 0 A := by
  intro n N X _ hX
  simpa using (sectionNorm_left n ha X).trans hX

theorem tests_right {k : ℕ} {A B : Op} (ha : D.Tests k A) (hb : ‖B‖ ≤ 1) :
    D.Tests k (A * B) := by
  intro n N X hx hs
  rw [mul_assoc]
  exact ha n N _ ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hx))
    ((sectionNorm_left n hb _).trans hs)

private theorem split_sum (k N h : ℕ) (hh : h < N) :
    (∑ l ∈ range N, D.d (max (h+1) l) * D.d l ^ k) +
      (D.d h - D.d (h+1)) * ∑ l ∈ range (h+1), D.d l ^ k =
    ∑ l ∈ range N, D.d (max h l) * D.d l ^ k := by
  rw [mul_sum, eq_comm, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  refine (sum_subset (range_mono hh) ?_).symm.trans ?_
  · intro i hi hi'
    have H : h+1 ≤ i := by simpa using hi'
    rw [max_eq_right (show h ≤ i by omega), max_eq_right H, sub_self]
  · refine sum_congr rfl fun i hi => ?_
    have H := mem_range.mp hi
    rw [max_eq_left (by omega), max_eq_left (by omega), sub_mul]

private theorem test_clip {k : ℕ} {A : Op} (ha : D.Tests k A)
    (n N : ℕ) (X : Op) (hx : ‖X‖ ≤ 1) (hs : sectionNorm n X ≤ N)
    (h : ℕ) (hh : h ≤ N) :
    sectionNorm n (A * D.clip h * X) ≤
      ∑ l ∈ range N, D.d (max h l) * D.d l ^ k := by
  induction hh using Nat.decreasingInduction with
  | self =>
    obtain ⟨V, hv, he⟩ := D.clip_factor N
    rw [he, mul_smul_comm, smul_mul_assoc, sectionNorm_smul _ _ (D.pos _).le]
    apply le_trans (mul_le_mul_of_nonneg_left (D.tests_right ha hv n N X hx hs) (D.pos N).le)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun l hl => by rw [max_eq_left (mem_range.mp hl).le])
  | of_succ h hh ih =>
    have hc := sub_nonneg.mpr (D.decr (Nat.le_succ h))
    rw [D.clip_step h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    refine (sectionNorm_add _ _ _).trans ?_
    rw [sectionNorm_smul _ _ hc, ← D.split_sum k N h hh]
    apply add_le_add ih
    apply mul_le_mul_of_nonneg_left _ hc
    rw [mul_assoc]
    exact ha n (h+1) _ ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (lowModes_norm _)).trans hx))
      (sectionNorm_low n _ hx)

theorem tests_clip {k : ℕ} {A : Op} (ha : D.Tests k A) :
    D.Tests (k+1) (A * D.clip 0) := by
  intro n N X hx hs
  simpa only [zero_max, pow_succ'] using D.test_clip ha n N X hx hs 0 (Nat.zero_le N)

theorem tests_hs {k : ℕ} {A : Op} (ha : D.Tests k A) {M : ℝ}
    (hb : ∀ N : ℕ, ∑ l ∈ range N, D.d l ^ k ≤ M) : HS A ∧ hsNorm A ≤ M := by
  apply hs_of_sections
  intro n
  have hn : sectionNorm n 1 ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sectionNorm_sq]
    change ∑ i ∈ range n, ‖basis i‖^2 ≤ (n:ℝ)^2
    simp only [basis_norm, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (show n ≤ n^2 by nlinarith)
  simpa using (ha n n 1 (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro v; rw [one_mul]; exact le_rfl) hn).trans (hb n)

end Envelope
end Pendulum.Spherical
