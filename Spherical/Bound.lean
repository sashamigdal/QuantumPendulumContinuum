module

public import Spherical.High
public import Spherical.Low
public import Spherical.Envelope

/-!
# Free spectral bounds with the spherical multiplicity

The gap and decay from the Jacobi recurrence and the low-degree expansion
give one rational envelope on all degrees. Summing powers of this envelope
proves the smoothing bound of §S38.6 with a larger absolute constant.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

/-- The high-degree gap 1/256 divided by the square of the decay constant 32. -/
def gap : ℝ := 1/262144

theorem gap_pos : 0 < gap := by norm_num [gap]

private theorem low_gap (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (h : (l:ℝ)*(l+1)*Real.sin (δ/2)^2 ≤ 1) :
    (p l δ)^2 + 3/20 * (l:ℝ)^2 * δ^2 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := p_low l δ h
  have h₃ := (abs_le.mp (p_abs_le_one l δ hδ hd)).2
  have hp : 0 ≤ p l δ := by linarith
  have h₄ := mul_le_mul_of_nonneg_left (sin_lower δ hδ hd) (sq_nonneg (l:ℝ))
  linarith [mul_le_mul_of_nonneg_left h₃ hp,
    show 0 ≤ (l:ℝ)*Real.sin (δ/2)^2 by positivity]

/-- The scalar spectral bound on every mode at or above the cutoff. -/
theorem p_cutoff (l L : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (hl : L ≤ l) (hs : L * δ ≤ 1) : (p l δ)^2 ≤ 1 - gap * (L:ℝ)^2 * δ^2 := by
  unfold gap
  rcases le_or_gt ((l:ℝ)*(l+1)*Real.sin (δ/2)^2) 1 with h | h
  · have h' : (L:ℝ)^2 * δ^2 ≤ (l:ℝ)^2 * δ^2 := by gcongr
    linarith [low_gap l δ hδ hd h, show 0 ≤ (L:ℝ)^2 * δ^2 by positivity]
  · linarith [p_high_gap l δ hδ hd h, pow_le_pow_left₀ (by positivity) hs 2]

/-- A single envelope for the low and high angular ranges. -/
theorem p_envelope (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) :
    p l δ ^ 4 * (1 + gap * δ^2 * (l:ℝ)^2) ≤ 1 := by
  have hp : p l δ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one l δ hδ hd)
  have hp' : p l δ ^ 4 ≤ p l δ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (p l δ))]
  unfold gap
  rcases le_or_gt ((l:ℝ)*(l+1)*Real.sin (δ/2)^2) 1 with h | h
  · have hu := mul_le_mul_of_nonneg_right (hp'.trans hp)
      (by positivity : 0 ≤ δ^2 * (l:ℝ)^2)
    linarith [low_gap l δ hδ hd h, show 0 ≤ δ^2 * (l:ℝ)^2 by positivity]
  · have hu := pow_le_pow_left₀ (by positivity) (p_high_decay l δ hδ hd) 2
    linarith [p_high_gap l δ hδ hd h]

theorem weighted_le (l k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (hk : 4 ≤ k) :
    (2*(l:ℝ)+1) * (p l δ ^ k)^2 ≤ majorant (k * (gap * δ^2) / 7) l :=
  weighted_power_bound l k hk (mul_nonneg gap_pos.le (sq_nonneg _))
    (p_abs_le_one l δ hδ hd) (p_envelope l δ hδ hd)

theorem p_summable (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) (hk : 4 ≤ k) :
    Summable (fun l : ℕ => (2*(l:ℝ)+1) * (p l δ ^ k)^2) := by
  have hk' : 0 < k := by omega
  have := gap_pos
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun l => weighted_le l k δ hδ hd hk) (majorant_summable (by positivity))

/-- Sum of squared free multipliers with multiplicity `2l+1`. -/
theorem p_sum_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) (hk : 4 ≤ k) :
    ∑' l : ℕ, ((2*(l:ℝ)+1) * (p l δ ^ k)^2) ≤ 1 + 3 / (k * (gap * δ^2) / 7) := by
  have hk' : 0 < k := by omega
  have := gap_pos
  have ha : 0 < k * (gap * δ^2) / 7 := by positivity
  exact ((p_summable k δ hδ hd hk).tsum_le_tsum (fun l => weighted_le l k δ hδ hd hk)
    (majorant_summable ha)).trans (majorant_sum ha)

end Pendulum.Spherical
