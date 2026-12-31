module

public import Spherical.BlockGap

/-!
# Gap and smoothing at all interior angles

The Legendre recurrence gives the gap sin²β/2 on the complement of
the constants. The first two degrees suffice to bound the decreasing
quadratic energy. For smoothing on a compact interval the oblique
decay estimate and this gap give one common decreasing profile.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

private def legendreEnergy (β : ℝ) (l : ℕ) :=
  (Real.sin β)^2 * p l β ^ 2 + (p (l+1) β - Real.cos β * p l β)^2

private theorem legendreEnergy_step (β : ℝ) (l : ℕ) :
    legendreEnergy β (l+1) ≤ legendreEnergy β l := by
  have e : ((l:ℝ)+2) * (p (l+2) β - Real.cos β * p (l+1) β) =
      -((l:ℝ)+1) * (p l β - Real.cos β * p (l+1) β) := by
    linarith only [p_recur l β]
  have h : |p (l+2) β - Real.cos β * p (l+1) β| ≤
      |p l β - Real.cos β * p (l+1) β| := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (l:ℝ) + 2)
    rw [← abs_of_pos (by positivity : (0:ℝ) < (l:ℝ) + 2), ← abs_mul, e,
      abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (l:ℝ)+1),
      abs_of_pos (by positivity : (0:ℝ) < (l:ℝ)+2)]
    gcongr
    linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hs
  unfold legendreEnergy
  linear_combination hs + (p (l+1) β ^ 2 - p l β ^ 2) * Real.sin_sq_add_cos_sq β

private theorem legendreEnergy_one (β : ℝ) :
    legendreEnergy β 1 = (Real.sin β)^2 * (1 - 3/4 * (Real.sin β)^2) := by
  have ht := p_recur 0 β
  norm_num at ht
  have he : p 2 β - Real.cos β * p 1 β = -(Real.sin β)^2 / 2 := by
    rw [p_one]
    linarith [Real.sin_sq_add_cos_sq β]
  rw [legendreEnergy, he, p_one]
  linear_combination Real.sin β ^ 2 * Real.sin_sq_add_cos_sq β

/-- The squared Legendre multiplier loses at least sin²β/2 in each
positive degree. -/
theorem p_oblique_gap (β : ℝ) (h : 0 < β ∧ β < Real.pi) (l : ℕ) (hl : 1 ≤ l) :
    p l β ^ 2 ≤ 1 - (Real.sin β)^2 / 2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hm := (antitone_nat_of_succ_le (legendreEnergy_step β)) hl
  rw [legendreEnergy_one, legendreEnergy] at hm
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  linarith [sq_nonneg (p (l+1) β - Real.cos β * p l β), sq_nonneg ((Real.sin β)^2)]

theorem fullStep_energy (β : ℝ) (h : 0 < β ∧ β < Real.pi) (v : Modes) :
    ‖fullStep β v‖^2 + Real.sin β ^ 2 / 2 * ‖v - v 0 • basis 0‖^2 ≤ ‖v‖^2 := by
  refine hasSum_le ?_ ((parseval _).add ((parseval _).mul_left _)) (parseval _)
  intro i
  change ‖fullStep β v i‖^2 + Real.sin β ^ 2 / 2 * ‖v i - v 0 * basis 0 i‖^2 ≤ ‖v i‖^2
  rw [fullStep_apply β h]
  by_cases hi : i = 0
  · subst i
    simp [basis]
  rw [basis, lp.single_apply_ne _ _ _ hi, mul_zero, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hp := p_oblique_gap β h i.sqrt (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hi))
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v i‖)]

private theorem fullStep_fix (β : ℝ) (h : 0 < β ∧ β < Real.pi) :
    fullStep β (basis 0) = basis 0 := by
  apply lp.ext
  funext i
  rw [fullStep_apply β h]
  by_cases hi : i = 0
  · simp [hi]
  rw [basis, lp.single_apply_ne _ _ _ hi, mul_zero]

/-- Two consecutive biased steps contract uniformly when the sine of
the turning angle and the field magnitude are bounded below. -/
theorem oblique_pair_gap {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {β b : ℝ}, (0 < β ∧ β < Real.pi) → s ≤ Real.sin β → a ≤ |b| →
      ‖(phase (2*b) * fullStep β)^2‖ ≤ Real.exp (-c) := by
  obtain ⟨d, hd, hd', hsep⟩ := phase_separation ha
  refine ⟨(d^2 / 16) * (s^2 / 2), by positivity, fun {β b} h hs' hb => ?_⟩
  rw [sq, mul_assoc, ← mul_assoc (fullStep β)]
  refine (norm_mul_le _ _).trans ?_
  rw [phase_norm, one_mul]
  refine (sandwich_gap (by positivity) hd hd' (fullStep_norm β) (fullStep_fix β h)
    (phase_norm _).le (hsep hb) (fullStep_energy β h)).trans ?_
  rw [neg_mul, Real.exp_le_exp, neg_le_neg_iff]
  gcongr

private theorem oblique_profile {β s : ℝ} (h : 0 < β ∧ β < Real.pi) (hs : 0 < s)
    (hs' : s ≤ Real.sin β) (l : ℕ) : |p l β| ≤ (profile (s^2)).d l := by
  have := gap_pos
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ((profile (s^2)).pos l).le
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + gap * (s^2)^2 * (l:ℝ)^2)
  rw [profile_eq]
  by_cases hl : l = 0
  · simp [hl]
  obtain ⟨_,hd⟩ := p_oblique β h l
  have hp := p_oblique_gap β h l (Nat.one_le_iff_ne_zero.mpr hl)
  have h₂ : p l β ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.sin β)]
  have h₄ : p l β ^ 4 ≤ p l β ^ 2 := by nlinarith [sq_nonneg (p l β)]
  have h₅ : (l:ℝ) * s * p l β ^ 2 ≤ 16 := by
    refine le_trans ?_ hd
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₅ 2) (sq_nonneg s)
  unfold gap
  linarith [pow_le_pow_left₀ hs.le hs' 2, sq_nonneg s]

/-- Eight steps with the same field are uniformly Hilbert–Schmidt on
a compact subinterval of the open angular range. -/
theorem oblique_smoothing {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ {β : ℝ}, (0 < β ∧ β < Real.pi) → s ≤ Real.sin β → ∀ b : ℝ,
      HS ((phase (2*b) * fullStep β)^8) ∧ hsNorm ((phase (2*b) * fullStep β)^8) ≤ M := by
  have := gap_pos
  refine ⟨1 + 3 / ((↑(4:ℕ):ℝ) * (gap * (s^2)^2) / 7), by positivity, fun {β} h hs' b => ?_⟩
  let D := profile (s^2)
  have hd (l : ℕ) : |p l β / D.d l| ≤ 1 := by
    rw [abs_div, abs_of_pos (D.pos l), div_le_one (D.pos l)]
    exact oblique_profile h hs hs' l
  let V := diag _ hd
  have he : fullStep β = D.clip 0 * V := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change fullStep β x i = D.clip 0 (V x) i
    simp only [fullStep_apply β h, Envelope.clip, V, diag_apply, zero_max, Complex.ofReal_div]
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (D.pos i.sqrt).ne')]
  have ht (n : ℕ) : D.Tests n ((phase (2*b) * fullStep β)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact D.tests_zero norm_one.le
    | succ n ih =>
      rw [pow_succ]
      have ht := D.tests_right (D.tests_clip (D.tests_right ih (phase_norm (2*b)).le))
        (show ‖V‖ ≤ 1 from diag_norm _ _)
      simpa only [he, ← mul_assoc] using ht
  exact D.tests_hs (ht 8) (profile_partial _ (by positivity) 4 le_rfl)

end Pendulum.Spherical
