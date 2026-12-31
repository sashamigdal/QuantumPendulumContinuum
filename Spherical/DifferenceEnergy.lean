module

public import Spherical.Difference
public import Spherical.PairComparison
public import Spherical.SharpSmoothing

/-!
# Energy smoothing of the perturbed arc

The diagonal energy operator E commutes with T. Summing the successive
losses of squared norm gives ‖E Tᵏ‖ ≤ 1/√(k+1). Telescoping the powers
of the perturbed pair against free pairs costs a sum of these bounds,
at most 2√k. The uniform quadratic comparison then gives an operator
bound proportional to δ at positive scaled times.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap

def lossOp (δ : ℝ) : Op :=
  diag (fun l => Real.sqrt (1 - p l δ ^ 2)) (by
    intro l
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact sub_le_self _ (sq_nonneg _))

variable {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
include hd hu

theorem lossOp_norm_apply (v : Modes) : ‖lossOp δ v‖ = stepLoss δ v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  erw [stepLoss_sq]
  apply (parseval _).unique
  refine ((parseval v).sub (parseval (step δ v))).congr_fun ?_
  intro i
  have h : p i.sqrt δ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one _ _ hd hu)
  simp only [lossOp, diag_apply, step_apply _ hd hu, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem stepLoss_step (v : Modes) : stepLoss δ (step δ v) ≤ stepLoss δ v := by
  rw [← lossOp_norm_apply hd hu, ← lossOp_norm_apply hd hu]
  have h : lossOp δ (step δ v) = step δ (lossOp δ v) := by
    apply lp.ext
    funext i
    simp only [lossOp, diag_apply, step_apply _ hd hu]
    ring
  rw [h]
  exact contraction (step_norm _) _

private theorem free_energy (v : Modes) (k : ℕ) :
    ((k:ℝ)+1) * stepLoss δ ((step δ ^ k) v) ^ 2 +
      ‖step δ ((step δ ^ k) v)‖^2 ≤ ‖v‖^2 := by
  induction k with
  | zero => simp [stepLoss_sq]
  | succ k ih =>
    let w := (step δ ^ k) v
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (stepLoss_step hd hu w) 2)
      (show (0:ℝ) ≤ k+1 by positivity)
    rw [Nat.cast_succ, pow_succ' (step δ), mul_apply_eq_comp]
    change ((k:ℝ)+1+1) * stepLoss δ (step δ w) ^ 2 +
      ‖step δ (step δ w)‖^2 ≤ ‖v‖^2
    change ((k:ℝ)+1) * stepLoss δ w ^ 2 + ‖step δ w‖^2 ≤ ‖v‖^2 at ih
    change ((k:ℝ)+1) * stepLoss δ (step δ w) ^ 2 ≤ _ at he
    linarith only [ih,he,stepLoss_sq δ (step δ w)]

theorem lossOp_free (k : ℕ) :
    ‖lossOp δ * (step δ ^ 2)^k‖ ≤ 1 / Real.sqrt ((k:ℝ)+1) := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [mul_apply_eq_comp, ← pow_mul, lossOp_norm_apply hd hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity), one_pow, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  have h := free_energy hd hu v (2*k)
  push_cast at h
  linarith only [h, sq_nonneg ‖step δ ((step δ ^ (2*k)) v)‖,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (stepLoss δ ((step δ ^ (2*k)) v)))]

omit hd hu in
private theorem root_increment (k : ℕ) :
    1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * (Real.sqrt ((k:ℝ)+1) - Real.sqrt k) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
    sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt k)]

private theorem loss_difference {P : Op} (hp : ‖P‖ ≤ 1) (k : ℕ) :
    ‖lossOp δ * P^k - lossOp δ * (step δ ^ 2)^k‖ ≤
      2 * Real.sqrt k * ‖P-step δ ^ 2‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let L := lossOp δ
    let R := step δ ^ 2
    have he : L * P^(k+1) - L * R^(k+1) =
        (L * P^k - L * R^k) * P + L * R^k * (P-R) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel, mul_assoc, mul_assoc]
    change ‖L * P^(k+1) - L * R^(k+1)‖ ≤ _
    rw [he,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (norm_mul_le (L * P^k - L * R^k) P).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ih)
    have h₂ := (norm_mul_le (L * R^k) (P-R)).trans
      (mul_le_mul_of_nonneg_right ((lossOp_free hd hu k).trans (root_increment k))
        (norm_nonneg _))
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold R
    ring

theorem lossOp_pair {b C : ℝ} (hc : ‖pair δ b - step δ ^ 2‖ ≤ C * δ^2) (k : ℕ) :
    ‖lossOp δ * pair δ b ^ k‖ ≤ 1 / Real.sqrt ((k:ℝ)+1) + 2 * Real.sqrt k * (C * δ^2) := by
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add
    ((loss_difference hd hu (pair_norm δ b) k).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))) (lossOp_free hd hu k))
  rwa [add_comm] at h

theorem lossOp_arc {b C a t : ℝ} {k : ℕ} (hC : 0 ≤ C) (ha : 0 < a)
    (hr : a ≤ k * δ^2) (ht : k * δ^2 ≤ t)
    (hc : ‖pair δ b - step δ ^ 2‖ ≤ C * δ^2) :
    ‖lossOp δ * pair δ b ^ k‖ ≤ δ * (1 / Real.sqrt a + 2*C*Real.sqrt t) := by
  have hs : Real.sqrt a ≤ Real.sqrt ((k:ℝ)+1) * δ := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by linarith [sq_nonneg δ]⟩
  have hs' : Real.sqrt (k:ℝ) * δ ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ht
  refine (lossOp_pair hd hu hc k).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · linarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ C*δ by positivity)]

omit hd hu in
theorem split_clock {k : ℕ} {a t : ℝ} (hk : 4 ≤ k)
    (hr : a ≤ k * δ^2) (ht : k * δ^2 ≤ t) :
    ∃ j m : ℕ, k = m + j ∧ 2 ≤ j ∧ a/3 ≤ j * δ^2 ∧ a/3 ≤ m * δ^2 ∧ m * δ^2 ≤ t := by
  let j := k / 2
  let m := k - j
  refine ⟨j,m,by unfold m j; omega,by unfold j; omega,?_,?_,?_⟩
  · have hh : (k:ℝ) ≤ 3 * j := by exact_mod_cast (show k ≤ 3*j by unfold j; omega)
    linarith only [hr,mul_le_mul_of_nonneg_right hh (sq_nonneg δ)]
  · have hh : (k:ℝ) ≤ 3 * m := by exact_mod_cast (show k ≤ 3*m by unfold m j; omega)
    linarith only [hr,mul_le_mul_of_nonneg_right hh (sq_nonneg δ)]
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k j) (sq_nonneg δ)) ht

theorem pair_arc_smoothing {b a : ℝ} {j : ℕ} (hj : 2 ≤ j) (ha : 0 < a)
    (hr : a/3 ≤ j * δ^2) :
    HS (pair δ b ^ j) ∧ hsNorm (pair δ b ^ j) ≤ Real.sqrt (2 + 84 / (a * gap)) := by
  obtain ⟨h,h'⟩ := pair_smoothing_sharp δ b hd hu hj
  have hg := gap_pos
  have hj' : 0 < j := by omega
  refine ⟨h, h'.trans (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr hg.le]

omit hd hu in
/-- One long arc smooths by order δ in Hilbert–Schmidt norm. -/
theorem lossOp_arc_hs {a : ℝ} (ha : 0 < a) (t B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ b : ℝ} {k : ℕ}, 0 < δ → δ ≤ Real.pi/4 → |b| ≤ B →
      4 ≤ k → a ≤ k * δ^2 → k * δ^2 ≤ t →
      HS (lossOp δ * pair δ b ^ k) ∧ hsNorm (lossOp δ * pair δ b ^ k) ≤ M * δ := by
  obtain ⟨C,hC,hc⟩ := pair_comparison_uniform B
  have hg := gap_pos
  refine ⟨(1 / Real.sqrt (a/3) + 2*C*Real.sqrt t) * Real.sqrt (2 + 84 / (a*gap)),by positivity,?_⟩
  intro δ b k hd hu hb hk hr ht
  obtain ⟨j,m,rfl,hj,hj',hm,hm'⟩ := split_clock hk hr ht
  obtain ⟨hp,hp'⟩ := pair_arc_smoothing (b := b) hd hu hj ha hj'
  have h := lossOp_arc hd hu hC (by positivity) hm hm' (hc _ _ hd hu hb)
  rw [pow_add, ← mul_assoc]
  refine ⟨hp.left _,(hp.leftBound _).trans ((mul_le_mul h hp' (Real.sqrt_nonneg _)
    (by positivity)).trans_eq ?_)⟩
  ring

end Pendulum.Spherical
