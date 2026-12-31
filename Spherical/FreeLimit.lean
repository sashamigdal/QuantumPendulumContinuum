module

public import Spherical.Bound
public import Continuum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The free spherical continuum limit

In the harmonic basis each eigenvalue occurs 2l+1 times. The generator
limit gives the heat multiplier for each fixed degree. A single summable
majorant, valid for all sufficiently late walks, lets us take the limit
both in the trace and in the squared Hilbert–Schmidt norm. In particular,
the limiting free trace is at least the contribution of the constant mode.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- The degree-l multiplier of the heat evolution with generator Δ/4. -/
def freeHeat (t : ℝ) (l : ℕ) : ℝ := Real.exp (-t * (l : ℝ) * (l+1 : ℝ) / 4)

theorem freeHeat_pos (t : ℝ) (l : ℕ) : 0 < freeHeat t l := Real.exp_pos _

@[simp] theorem freeHeat_zero (t : ℝ) : freeHeat t 0 = 1 := by simp [freeHeat]

theorem freeHeat_le_one {t : ℝ} (ht : 0 ≤ t) (l : ℕ) : freeHeat t l ≤ 1 := by
  rw [freeHeat, Real.exp_le_one_iff]
  linarith only [show 0 ≤ t * (l : ℝ) * (l+1 : ℝ) by positivity]

theorem free_heat_bound {t : ℝ} (ht : 0 < t) (l : ℕ) :
    (2 * (l : ℝ) + 1) * freeHeat t l ≤ majorant (t / 8) l := by
  have h : 1 + t / 8 * (l : ℝ)^2 ≤ Real.exp (t * l * (l+1 : ℝ) / 8) := by
    linarith only [Real.add_one_le_exp (t * l * (l+1 : ℝ) / 8),
      show 0 ≤ t * (l : ℝ) by positivity]
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (Real.exp _), ← Real.exp_add] at hsq
  unfold freeHeat majorant
  rw [show -t * (l : ℝ) * (l+1 : ℝ) / 4 =
      -(t * l * (l+1 : ℝ) / 8 + t * l * (l+1 : ℝ) / 8) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

theorem free_heat_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * freeHeat t l) :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (freeHeat_pos t l).le)
    (free_heat_bound ht) (majorant_summable (by positivity))

theorem free_trace_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ ∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat t l := by
  simpa using (free_heat_summable ht).le_tsum 0
    (fun l _ => mul_nonneg (by positivity) (freeHeat_pos t l).le)

private theorem power_limit {r : ℕ → ℕ} {y : ℕ → ℝ} {u : ℝ}
    (hy : Tendsto y atTop (𝓝 1))
    (hu : Tendsto (fun n => (r n : ℝ) * (y n - 1)) atTop (𝓝 u)) :
    Tendsto (fun n => y n ^ r n) atTop (𝓝 (Real.exp u)) := by
  have hy' := hy.eventually_const_lt zero_lt_one
  have hl := hu.div hy one_ne_zero
  rw [div_one] at hl
  have hlog : Tendsto (fun n => (r n : ℝ) * Real.log (y n)) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hy'] with n hn
      rw [Pi.div_apply, mul_div_assoc, sub_div, div_self hn.ne', one_div]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hn) (by positivity)
    · filter_upwards [hy'] with n hn
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) (by positivity)
  refine ((Real.continuous_exp.tendsto u).comp hlog).congr' ?_
  filter_upwards [hy'] with n hn
  simp only [Function.comp_apply, Real.exp_natCast_mul, Real.exp_log hn]

variable {δ : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}

private theorem angle_ne (ht : 0 < t)
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, δ n ≠ 0 := by
  filter_upwards [clock.eventually_const_lt ht] with n hn
  intro hz
  simp [hz] at hn

/-- The free power on any fixed spherical harmonic. The clock and the small-angle
condition alone suffice, with no separate growth assumption on the exponent. -/
theorem free_mode_limit (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) (l : ℕ) :
    Tendsto (fun n => p l (δ n) ^ (2 * r n)) atTop (𝓝 (freeHeat t l)) := by
  have hd' : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd, angle_ne ht clock⟩
  have hg := clock.mul ((p_generator l).comp hd')
  have hy := ((p_tendsto l).comp hd).pow 2
  rw [one_pow] at hy
  simp only [pow_mul, freeHeat]
  apply power_limit hy
  rw [show -t * (l : ℝ) * (l+1 : ℝ) / 4 = t * (-((l : ℝ) * (l+1 : ℝ)) / 4) by ring]
  refine hg.congr' ?_
  filter_upwards [angle_ne ht clock] with n hn
  simp only [Function.comp_apply]
  field_simp

private theorem p_abs_angle (l : ℕ) (δ : ℝ) : p l |δ| = p l δ := by
  rcases le_total 0 δ with h | h
  · rw [abs_of_nonneg h]
  · simp [p, abs_of_nonpos h, neg_div]

private theorem majorant_decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (l : ℕ) :
    majorant b l ≤ majorant a l := by
  have hb := ha.trans hab
  unfold majorant
  gcongr

/-- Uniform summable bound for the free powers with the full spherical multiplicity. -/
theorem free_eventual_bound (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ l : ℕ, (2 * (l : ℝ) + 1) * p l (δ n) ^ (2 * r n) ≤
      majorant (t * gap / 28) l := by
  have hδ := hd.abs
  rw [abs_zero] at hδ
  filter_upwards [angle_ne ht clock, hδ.eventually_le_const (by positivity : 0 < Real.pi / 4),
    clock.eventually_const_le (half_lt_self ht),
    (pairs_grow ht hd clock).eventually (eventually_ge_atTop 4)] with n hn hu hc hr
  intro l
  have hg := gap_pos
  have hb := weighted_le l (r n) |δ n| (abs_pos.mpr hn) hu hr
  rw [p_abs_angle, sq_abs] at hb
  rw [Nat.mul_comm, pow_mul]
  exact hb.trans (majorant_decreasing (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right hc hg.le]) l)

private theorem free_eventual_range (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ l : ℕ, p l (δ n) ^ (2 * r n) ∈ Set.Icc (0 : ℝ) 1 := by
  have hδ := hd.abs
  rw [abs_zero] at hδ
  filter_upwards [angle_ne ht clock, hδ.eventually_le_const (by positivity : 0 < Real.pi / 4)]
    with n hn hu
  intro l
  have hp := p_abs_le_one l |δ n| (abs_pos.mpr hn) hu
  rw [p_abs_angle] at hp
  rw [pow_mul]
  exact ⟨by positivity, pow_le_one₀ (sq_nonneg _) (by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp)⟩

theorem free_eventual_summable (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * p l (δ n) ^ (2 * r n)) := by
  have hg := gap_pos
  filter_upwards [free_eventual_bound ht hd clock, free_eventual_range ht hd clock] with n hb hu
  exact Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (hu l).1) hb
    (majorant_summable (by positivity))

/-- Free trace in the clock scaling. -/
theorem free_trace_limit (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => ∑' l : ℕ, (2 * (l : ℝ) + 1) * p l (δ n) ^ (2 * r n))
      atTop (𝓝 (∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat t l)) := by
  have hg := gap_pos
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n (l : ℕ) => (2 * (l : ℝ) + 1) * p l (δ n) ^ (2 * r n))
    (g := fun l : ℕ => (2 * (l : ℝ) + 1) * freeHeat t l)
    (majorant_summable (show 0 < t * gap / 28 by positivity))
    (fun l => (free_mode_limit ht hd clock l).const_mul _) ?_
  filter_upwards [free_eventual_bound ht hd clock, free_eventual_range ht hd clock] with n hb hu
  intro l
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hu l).1)]
  exact hb l

private theorem diff_sq_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : (x-y)^2 ≤ x + y := by
  nlinarith only [mul_nonneg hx.1 hy.1, mul_le_of_le_one_right hx.1 hx.2,
    mul_le_of_le_one_right hy.1 hy.2]

/-- The Hilbert–Schmidt series is genuinely summable for all late walks. -/
theorem free_hs_eventual_summable (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, Summable (fun l : ℕ =>
      (2 * (l : ℝ) + 1) * (p l (δ n) ^ (2 * r n) - freeHeat t l)^2) := by
  filter_upwards [free_eventual_summable ht hd clock, free_eventual_range ht hd clock]
    with n hs hu
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hs.add (free_heat_summable ht))
  intro l
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (diff_sq_le (hu l) ⟨(freeHeat_pos t l).le, freeHeat_le_one ht.le l⟩) (by positivity)

/-- The squared Hilbert–Schmidt norm of the diagonal difference tends to zero. -/
theorem free_hs_limit (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => ∑' l : ℕ, (2 * (l : ℝ) + 1) * (p l (δ n) ^ (2 * r n) - freeHeat t l)^2)
      atTop (𝓝 0) := by
  have hg := gap_pos
  have hs := (majorant_summable (show 0 < t * gap / 28 by positivity)).add
    (free_heat_summable ht)
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun n (l : ℕ) => (2 * (l : ℝ) + 1) * (p l (δ n) ^ (2 * r n) - freeHeat t l)^2)
    (g := fun _ : ℕ => (0 : ℝ)) (𝓕 := atTop) hs
  rw [tsum_zero] at h
  apply h
  · intro l
    simpa using (((free_mode_limit ht hd clock l).sub_const (freeHeat t l)).pow 2).const_mul
      (2 * (l : ℝ) + 1)
  · filter_upwards [free_eventual_bound ht hd clock, free_eventual_range ht hd clock] with n hb hu
    intro l
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * (l : ℝ) + 1) * (p l (δ n) ^ (2 * r n) + freeHeat t l) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact diff_sq_le (hu l) ⟨(freeHeat_pos t l).le, freeHeat_le_one ht.le l⟩
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hb l) le_rfl

/-- All even powers past the summability threshold have trace at least one. -/
theorem free_trace_finite_ge_one {N : ℕ} (hN : 8 ≤ N) (he : Even N)
    {d : ℝ} (h₀ : 0 < d) (h₁ : d ≤ Real.pi / 4) :
    1 ≤ ∑' l : ℕ, (2 * (l : ℝ) + 1) * p l d ^ N := by
  have hh := (p_summable (N / 2) d h₀ h₁ (by omega)).le_tsum 0 (fun l _ => by positivity)
  have hn : N / 2 * 2 = N := Nat.div_mul_cancel (even_iff_two_dvd.mp he)
  simpa only [← pow_mul, hn, p_zero, one_pow, Nat.cast_zero, mul_zero, zero_add, mul_one] using hh

/-- The denominator of the even walk in the original scaling of (S38.13). -/
theorem free_trace_N_limit {N : ℕ → ℕ} {ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hξ : 0 < ξ) (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    Tendsto (fun n => ∑' l : ℕ, (2 * (l : ℝ) + 1) * p l (δ n) ^ N n) atTop
      (𝓝 (∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (ξ^2) l)) := by
  have hm : Tendsto (fun n => (N n : ℝ) / N n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_self (show (N n : ℝ) ≠ 0 by positivity)).symm
  obtain ⟨hd, _, clock⟩ := arc_scaling hN zero_lt_one hξ hm hs
  rw [mul_one] at clock
  refine (free_trace_limit (by positivity) hd clock).congr' ?_
  filter_upwards [he] with n hn
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)]

/-- Eventual positivity of the original free denominator, including summability. -/
theorem free_trace_N_positive {N : ℕ → ℕ} {ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hξ : 0 < ξ) (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    ∀ᶠ n in atTop, 1 ≤ ∑' l : ℕ, (2 * (l : ℝ) + 1) * p l (δ n) ^ N n := by
  have hd : Tendsto δ atTop (𝓝 0) := by
    have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    refine (hs.div_atTop (Real.tendsto_sqrt_atTop.comp hN')).congr' ?_
    filter_upwards [hs.eventually_const_lt hξ] with n hn
    exact mul_div_cancel_left₀ _ (left_ne_zero_of_mul hn.ne')
  filter_upwards [he, hN.eventually (eventually_ge_atTop 8),
    hd.eventually_le_const (by positivity : 0 < Real.pi / 4), hs.eventually_const_lt hξ]
      with n hn h₈ hu hp
  exact free_trace_finite_ge_one h₈ hn (pos_of_mul_pos_right hp (Real.sqrt_nonneg _)) hu

end Pendulum.Spherical
