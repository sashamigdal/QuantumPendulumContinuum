module

public import Spherical.Legendre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Small angular momenta and the free generator

This proves the low-frequency inequalities of §S38.6 and quantifies the
free part of the generator limit in §S38.8. The estimate for a fixed mode
uses a fourth-order remainder in the angle.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Polynomial Filter Topology

/-- Unsigned term in the shifted Legendre series for nonnegative s. -/
def term (l : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (l.choose k : ℝ) * ((l+k).choose k : ℝ) * s^k

theorem leg_series (l : ℕ) (s : ℝ) :
    leg l s = ∑ k ∈ Finset.range (l+1), (-1 : ℝ)^k * term l s k := by
  unfold leg shiftedLegendre
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Nat.choose_symm_add (a := l)]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, term]
  ring

private theorem term_eq (l k : ℕ) (s : ℝ) :
    (((shiftedLegendre l).coeff k : ℤ) : ℝ) * s ^ k = (-1 : ℝ)^k * term l s k := by
  rw [coeff_shiftedLegendre, Nat.choose_symm_add (a := l)]
  unfold term
  push_cast
  ring

theorem term_step (l k : ℕ) (s : ℝ) :
    (k + 1 : ℝ)^2 * term l s (k+1) =
      ((l : ℝ) * (l + 1 : ℝ) - (k : ℝ) * (k + 1 : ℝ)) * s * term l s k := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (leg_coeff_succ l k)
  push_cast at h
  apply mul_left_cancel₀ (show (-1 : ℝ)^k ≠ 0 by positivity)
  have h₁ := term_eq l (k+1) s
  rw [pow_succ, pow_succ] at h₁
  linear_combination
    (k + 1 : ℝ)^2 * h₁ - s^k * s * h +
      (((l : ℝ) - k) * (l+k+1 : ℝ) * s) * term_eq l k s

private theorem term_nonneg (l k : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ term l s k := by
  unfold term
  positivity

private theorem term_decreasing (l k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (h : (l : ℝ) * (l+1 : ℝ) * s ≤ 1) : term l s (k+1) ≤ term l s k := by
  calc
    _ ≤ (k+1 : ℝ)^2 * term l s (k+1) :=
      le_mul_of_one_le_left (term_nonneg _ _ hs) (one_le_pow₀ (by simp))
    _ = _ := term_step l k s
    _ ≤ _ := mul_le_of_le_one_left (term_nonneg _ _ hs)
      (le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hs) h)

private def alt (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, (-1 : ℝ)^k * a k

private theorem alt_step (a : ℕ → ℝ) (n : ℕ) :
    alt a (n+1) = a 0 - alt (fun k => a (k+1)) n := by
  simp only [alt, Finset.sum_range_succ', pow_zero, one_mul, pow_succ, mul_neg_one,
    neg_mul, Finset.sum_neg_distrib]
  ring

private theorem alt_bounds (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k, 0 ≤ a k)
    (hd : ∀ k, a (k+1) ≤ a k) : 0 ≤ alt a n ∧ alt a n ≤ a 0 := by
  induction n generalizing a with
  | zero => simp [alt, ha]
  | succ n ih =>
    rw [alt_step]
    obtain ⟨h₀, h₁⟩ := ih (fun k => a (k+1)) (fun k => ha _) (fun k => hd _)
    exact ⟨sub_nonneg.mpr (h₁.trans (hd _)), sub_le_self _ h₀⟩

/-- The one-sided quadratic remainder includes the constant and linear modes. -/
theorem leg_remainder (l : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (h : (l : ℝ) * (l+1 : ℝ) * s ≤ 1) :
    0 ≤ leg l s - (1 - (l : ℝ) * (l+1 : ℝ) * s) ∧
      leg l s - (1 - (l : ℝ) * (l+1 : ℝ) * s) ≤ ((l : ℝ) * (l+1 : ℝ) * s)^2 / 4 := by
  have h₀ : term l s 0 = 1 := by simp [term]
  have h₁ : term l s 1 = (l : ℝ) * (l+1 : ℝ) * s := by simp [term]
  have h₂ : term l s 2 ≤ ((l : ℝ) * (l+1 : ℝ) * s)^2 / 4 := by
    have ht := term_step l 1 s
    rw [h₁] at ht
    push_cast at ht
    nlinarith [show 0 ≤ (l : ℝ) * (l+1 : ℝ) * s^2 by positivity]
  have hb := alt_bounds (fun k => term l s (k+1+1)) (l-1)
    (fun _ => term_nonneg _ _ hs) (fun _ => term_decreasing _ _ hs h)
  rw [leg_series]
  cases l with
  | zero => simp [term]
  | succ l =>
    change 0 ≤ alt (term _ s) _ - _ ∧ alt (term _ s) _ - _ ≤ _
    rw [alt_step, alt_step, h₀, h₁, show ∀ b c : ℝ, 1 - (b-c) - (1-b) = c by intros; ring]
    exact ⟨hb.1, hb.2.trans h₂⟩

theorem p_low (l : ℕ) (δ : ℝ) (h : (l : ℝ) * (l+1 : ℝ) * Real.sin (δ / 2)^2 ≤ 1) :
    1 - (l : ℝ) * (l+1 : ℝ) * Real.sin (δ / 2)^2 ≤ p l δ ∧
    p l δ ≤ 1 - 3/4 * (l : ℝ) * (l+1 : ℝ) * Real.sin (δ / 2)^2 := by
  unfold p
  obtain ⟨h₀,h₁⟩ := leg_remainder l _ (sq_nonneg _) h
  refine ⟨sub_nonneg.mp h₀, ?_⟩
  nlinarith only [h₁, mul_le_of_le_one_left
    (show 0 ≤ (l : ℝ) * (l+1 : ℝ) * Real.sin (δ / 2)^2 by positivity) h]

theorem sin_lower (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    δ^2 / 5 ≤ Real.sin (δ / 2)^2 := by
  have hd' : δ ≤ 1 := by linarith [Real.pi_le_four]
  have hsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hd'
  have h : 9 * δ / 20 ≤ Real.sin (δ / 2) := by
    nlinarith [Real.sin_ge_sub_cube (show 0 ≤ δ / 2 by positivity), mul_le_mul_of_nonneg_right hsq hδ.le]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

/-- The angular substitution changes δ²/4 by at most δ⁴/48. -/
theorem sin_quadratic (δ : ℝ) :
    0 ≤ δ^2 / 4 - Real.sin (δ / 2)^2 ∧ δ^2 / 4 - Real.sin (δ / 2)^2 ≤ δ^4 / 48 := by
  constructor
  · nlinarith only [Real.sin_sq_le_sq (x := δ / 2)]
  · have aux (x : ℝ) (hx : 0 ≤ x) : x^2 - Real.sin x ^ 2 ≤ x^4 / 3 := by
      nlinarith only [sq_nonneg (x - Real.sin x),
        mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx) hx]
    rcases le_total 0 δ with hd | hd
    · linarith only [aux (δ / 2) (by positivity)]
    · have h := aux (-(δ / 2)) (by linarith)
      rw [Real.sin_neg] at h
      linarith only [h]

/-- Explicit fourth-order error for the free pair in each low mode. -/
theorem p_pair_remainder (l : ℕ) (δ : ℝ)
    (h : (l : ℝ) * (l+1 : ℝ) * Real.sin (δ / 2)^2 ≤ 1) :
    0 ≤ p l δ^2 - 1 + (l : ℝ) * (l+1 : ℝ) * δ^2 / 2 ∧
    p l δ^2 - 1 + (l : ℝ) * (l+1 : ℝ) * δ^2 / 2 ≤
      ((l : ℝ) * (l+1 : ℝ) / 24 + 3 * ((l : ℝ) * (l+1 : ℝ))^2 / 32) * δ^4 := by
  let a := (l : ℝ) * (l+1 : ℝ)
  let s := Real.sin (δ / 2)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : 0 ≤ s := sq_nonneg _
  have ht : a * s ≤ a * (δ^2 / 4) :=
    mul_le_mul_of_nonneg_left (sub_nonneg.mp (sin_quadratic δ).1) ha
  have he : a * (δ^2 / 4 - s) ≤ a * (δ^4 / 48) :=
    mul_le_mul_of_nonneg_left (sin_quadratic δ).2 ha
  have hp : 0 ≤ p l δ - (1 - a * s) ∧ p l δ - (1 - a * s) ≤ (a * s)^2 / 4 :=
    leg_remainder l s hs h
  have hp₁ : 0 ≤ 1 - p l δ := by
    nlinarith only [hp.2,
      mul_le_of_le_one_left (mul_nonneg ha hs) (show a * s ≤ 1 from h), mul_nonneg ha hs]
  have hp₂ : (1 - p l δ)^2 ≤ (a * (δ^2 / 4))^2 :=
    pow_le_pow_left₀ hp₁ (by linarith only [hp.1, ht]) 2
  change 0 ≤ p l δ^2 - 1 + a * δ^2 / 2 ∧ _ ≤ (a / 24 + 3 * a^2 / 32) * δ^4
  constructor
  · nlinarith only [sq_nonneg (p l δ - 1), hp.1, ht]
  · change p l δ^2 - 1 + a * δ^2 / 2 ≤ _
    nlinarith only [hp.2, he, hp₂, pow_le_pow_left₀ (mul_nonneg ha hs) ht 2]

/-- Every fixed degree eventually falls in the low-frequency range. -/
theorem eventually_low (l : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝 0, (l : ℝ) * (l + 1 : ℝ) * Real.sin (δ / 2)^2 ≤ 1 := by
  have h : Tendsto (fun δ : ℝ => (l : ℝ) * (l + 1 : ℝ) * Real.sin (δ / 2)^2) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (((Real.continuous_sin.tendsto _).comp ((tendsto_id (α := ℝ) (x := (𝓝 0))).div_const 2)).pow 2).const_mul
      ((l : ℝ) * (l + 1 : ℝ))
  exact h.eventually_le_const zero_lt_one

/-- Convergence on a single harmonic for the unpaired step. -/
theorem p_tendsto (l : ℕ) : Tendsto (p l) (𝓝 0) (𝓝 1) := by
  have ht : Tendsto (fun δ : ℝ => Real.sin (δ / 2)^2) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (((Real.continuous_sin.tendsto _).comp ((tendsto_id (α := ℝ) (x := (𝓝 0))).div_const 2)).pow 2)
  have h (a : ℝ) : Tendsto (fun δ : ℝ => 1 - a * Real.sin (δ / 2)^2) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h ((l : ℝ) * (l+1 : ℝ))) (h (3/4 * (l : ℝ) * (l+1 : ℝ)))
    ((eventually_low l).mono fun δ hδ => (p_low l δ hδ).1)
    ((eventually_low l).mono fun δ hδ => (p_low l δ hδ).2)

/-- The two-step generator has eigenvalue −l(l+1)/4 in the limit. -/
theorem p_generator (l : ℕ) :
    Tendsto (fun δ : ℝ => (p l δ ^ 2 - 1) / (2 * δ ^ 2)) (𝓝[≠] 0)
      (𝓝 (-((l : ℝ) * (l + 1 : ℝ)) / 4)) := by
  let a := (l : ℝ) * (l+1 : ℝ)
  let C := a / 24 + 3 * a^2 / 32
  have ht : Tendsto (fun δ : ℝ => -a / 4 + (C/2) * δ^2) (𝓝[≠] 0) (𝓝 (-a/4)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_const_nhds (x := -a/4)).add
      (((tendsto_id (α := ℝ) (x := (𝓝 0))).pow 2).const_mul (C/2))
  have he : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 ∧ a * Real.sin (δ / 2)^2 ≤ 1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 from self_mem_nhdsWithin).and
      ((eventually_low l).filter_mono nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := -a/4)) ht ?_ ?_
  · filter_upwards [he] with δ hδ
    apply (le_div_iff₀ (by have := hδ.1; positivity : 0 < 2 * δ^2)).mpr
    unfold a
    linarith only [(p_pair_remainder l δ hδ.2).1]
  · filter_upwards [he] with δ hδ
    apply (div_le_iff₀ (by have := hδ.1; positivity : 0 < 2 * δ^2)).mpr
    unfold C a
    linarith only [(p_pair_remainder l δ hδ.2).2]

end Pendulum.Spherical
