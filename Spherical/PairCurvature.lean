module

public import Spherical.Block

/-!
# Finite differences of a powered pair

For a common polar field the first variation of the pair at zero is
a mixed commutator. The second difference eliminates it, leaving a
quadratic bound uniform when the total diffusion time is bounded.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

theorem phase_zero_field : phase 0 = 1 := by
  simp [phase, generator, scale]

private theorem pair_remainder {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (u : ℝ) :
    ‖pair δ u - pair δ 0 - bracket (bracket (generator u) (step δ)) (step δ)‖ ≤
      24*u^2*δ^2 := by
  have hscale : ‖scale u‖ = |u|/2 := by simp [scale]
  have h₁ : ‖bracket (generator u) (step δ)‖ ≤ |u|/2*(4*δ) := by
    rw [generator, bracket_scale_left, norm_smul, hscale]
    exact mul_le_mul_of_nonneg_left (latitude_first δ hd hu) (by positivity)
  have h₂ : ‖bracket (generator u) (bracket (generator u) (step δ))‖ ≤
      |u|/2*(|u|/2*(32*δ^2)) := by
    rw [generator, bracket_scale_left, bracket_scale_left, bracket_scale_right, norm_smul,
      norm_smul, hscale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (latitude_second δ hd hu)
      (by positivity)) (by positivity)
  have hcurv (s : ℝ) : ‖curvature (generator u) (step δ) s‖ ≤ 24*u^2*δ^2 := by
    refine (curvature_bound (gen_skew u) (step_norm δ) s).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₂ (pow_le_pow_left₀ (norm_nonneg _) h₁ 2))
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    ring_nf
    rw [sq_abs]
    ring
  rw [show pair δ 0 = step δ ^ 2 by simp [pair, phase_zero_field, sq], pair_path, path_taylor,
    add_sub_cancel_left]
  suffices h : ∀ s ∈ Set.uIoc (0:ℝ) 1,
      ‖(1-s) • curvature (generator u) (step δ) s‖ ≤ 24*u^2*δ^2 by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => (1-s) • curvature (generator u) (step δ) s) h
  rw [Set.uIoc_of_le zero_le_one]
  intro s hs
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans (hcurv s)

private theorem pair_increment {δ u : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hv : |u| ≤ 1) :
    ‖pair δ u - pair δ 0‖ ≤ 28*|u| * δ^2 := by
  have h₁ : ‖bracket (bracket (generator u) (step δ)) (step δ)‖ ≤ |u|/2*(8*δ^2) := by
    rw [generator, bracket_scale_left, bracket_scale_left, norm_smul, show ‖scale u‖ = |u|/2 by
      simp [scale]]
    exact mul_le_mul_of_nonneg_left (latitude_mixed δ hd hu) (by positivity)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (pair_remainder hd hu u) h₁).trans ?_)
  have h : u^2 ≤ |u| := by
    rw [← sq_abs u, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg δ)]

private theorem pair_central {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (u : ℝ) :
    ‖(pair δ u - pair δ 0) - (pair δ 0 - pair δ (-u))‖ ≤ 48*u^2*δ^2 := by
  have hn := pair_remainder hd hu (-u)
  rw [phase_neg, neg_bracket, neg_bracket, neg_sq] at hn
  have h := (norm_add_le _ _).trans (add_le_add (pair_remainder hd hu u) hn)
  convert h using 2
  · abel
  · ring

private theorem power_central {P Q R : Op} {D E : ℝ}
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    (he : ‖P-R‖ ≤ E) (hf : ‖Q-R‖ ≤ E) (hd : ‖(P-R)-(R-Q)‖ ≤ D) (k : ℕ) :
    ‖(P^k-R^k)-(R^k-Q^k)‖ ≤ k*D+2*k^2*E^2 := by
  have hE := (norm_nonneg _).trans he
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul {A : Op} (ha : ‖A‖ ≤ 1) (h : ‖A-R‖ ≤ E) :
        ‖(A-R)*(A^k-R^k)‖ ≤ E*(k*E) :=
      (norm_mul_le _ _).trans (mul_le_mul h ((power_difference ha hr k).trans
        (mul_le_mul_of_nonneg_left h (by positivity))) (norm_nonneg _) hE)
    have hid : (P^(k+1)-R^(k+1))-(R^(k+1)-Q^(k+1)) =
        R*((P^k-R^k)-(R^k-Q^k)) + ((P-R)-(R-Q))*R^k +
          (P-R)*(P^k-R^k) + (Q-R)*(Q^k-R^k) := by
      rw [pow_succ', pow_succ', pow_succ']
      noncomm_ring
    rw [hid, Nat.cast_succ]
    have h₀ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans ih)
    have h₁ := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (power_bound hr k)).trans hd)
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₀ h₁) (hmul hp he))
      (hmul hq hf)).trans ?_
    linarith [sq_nonneg E, show (0:ℝ) ≤ k*E^2 by positivity]

variable {N k : ℕ} {δ u t : ℝ}

theorem pair_pow_increment (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hv : |u| ≤ 1)
    (hk : k ≤ N) (ht : N*δ^2 ≤ t) :
    ‖pair δ u ^ k - pair δ 0 ^ k‖ ≤ 28*t*|u| := by
  have h : (k:ℝ)*δ^2 ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg _)).trans ht
  refine (power_difference (pair_norm _ _) (pair_norm _ _) k).trans
    ((mul_le_mul_of_nonneg_left (pair_increment hd hu hv) (by positivity)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg u)]

theorem pair_pow_central (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hv : |u| ≤ 1)
    (hk : k ≤ N) (ht : N*δ^2 ≤ t) :
    ‖(pair δ u ^ k - pair δ 0 ^ k) - (pair δ 0 ^ k - pair δ (-u) ^ k)‖ ≤
      (48*t+2*(28*t)^2)*u^2 := by
  have h : (k:ℝ)*δ^2 ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg _)).trans ht
  have hn := pair_increment hd hu (show |-u| ≤ 1 by rwa [abs_neg])
  rw [abs_neg] at hn
  refine (power_central (pair_norm _ _) (pair_norm _ _) (pair_norm _ _)
    (pair_increment hd hu hv) hn (pair_central hd hu u) k).trans ?_
  calc
    _ = (48*(k*δ^2)+2*(28*(k*δ^2))^2)*u^2 := by ring_nf; rw [sq_abs]; ring
    _ ≤ _ := by gcongr

end Pendulum.Spherical
