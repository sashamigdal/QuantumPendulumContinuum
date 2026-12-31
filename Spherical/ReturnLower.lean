module

public import Spherical.PathMeasure
public import Spherical.Midpoint
public import Spherical.Limit

/-!
# A common lower bound for the return mass and the heat trace

Degrees l ≤ 1/√t satisfy t l(l+1) ≤ 2. Their multipliers are at
least one half, by Bernoulli's inequality for the finite walk with
t = N δ² and the tangent line of the exponential for the heat trace.
Summing the multiplicities gives (1 + 1/t)/4 in both cases.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

private theorem sum_half_degrees (n : ℕ) :
    ∑ l ∈ range n, (2 * (l:ℝ) + 1) * (1/2) = (n:ℝ)^2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_low_degrees {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (hs : Summable (fun l : ℕ => (2 * (l:ℝ) + 1) * f l))
    (hp : ∀ l, 0 ≤ f l)
    (hl : ∀ l : ℕ, t * l * (l+1 : ℝ) ≤ 2 → 1/2 ≤ f l) :
    (1 + 1/t) / 4 ≤ ∑' l : ℕ, (2 * (l:ℝ) + 1) * f l := by
  let L := ⌊Real.sqrt (1/t)⌋₊
  calc
    _ ≤ ((↑(L+1 : ℕ) : ℝ)^2) / 2 := by
      rw [Nat.cast_succ]
      have hL : Real.sqrt (1/t) ≤ (L:ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2
      rw [Real.sq_sqrt (by positivity)] at h
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    _ = _ := (sum_half_degrees _).symm
    _ ≤ ∑ l ∈ range (L+1), (2 * (l:ℝ) + 1) * f l := by
      refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hl i ?_) (by positivity))
      have hi' : (i:ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      have hi'' := hi'.trans (Nat.floor_le (Real.sqrt_nonneg (1/t)))
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hi'' 2
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ ht] at h
      have hsq : (i:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) i
      nlinarith only [h, mul_le_mul_of_nonneg_left hsq ht.le]
    _ ≤ _ := hs.sum_le_tsum _ (fun l _ => mul_nonneg (by positivity) (hp l))

private theorem p_power_lower {δ : ℝ} {N : ℕ} (hn : 1 ≤ N) (l : ℕ)
    (hl : (N:ℝ) * δ^2 * l * (l+1 : ℝ) ≤ 2) : 1/2 ≤ p l δ ^ N := by
  let a := (l:ℝ) * (l+1 : ℝ) * Real.sin (δ/2)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hna : N * a ≤ (1:ℝ)/2 := by
    unfold a
    linarith only [hl, mul_le_mul_of_nonneg_left (sub_nonneg.mp (sin_quadratic δ).1)
      (by positivity : 0 ≤ (N:ℝ)*l*(l+1 : ℝ))]
  have ha' : a ≤ 1 := by
    have h : (1:ℝ) ≤ N := by exact_mod_cast hn
    linarith only [hna,le_mul_of_one_le_left ha h]
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -a) N
  rw [← sub_eq_add_neg] at h
  exact (show (1:ℝ)/2 ≤ 1 + N * -a by linarith only [hna]).trans
    (h.trans (pow_le_pow_left₀ (sub_nonneg.mpr ha') (p_low l δ ha').1 N))

/-- Lower bound at the physical angle π − δ, uniform in the walk length. -/
theorem fullStep_trace_lower {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi) {N : ℕ}
    (hn : 6 ≤ N) (he : Even N) :
    (1 + 1 / (N * δ^2)) / 4 ≤ (diagonalTrace (fullStep (Real.pi-δ) ^ N)).re := by
  have hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]
  have hδ := hd.1
  have hN : 0 < N := by omega
  rw [fullStep_trace _ hb _ hn, Complex.ofReal_re]
  apply sum_low_degrees (by positivity) (fullStep_summable _ hb N hn) (fun _ => he.pow_nonneg _)
  intro l hl
  rw [p_reflect, mul_pow, ← pow_mul, mul_comm l N, pow_mul, he.neg_one_pow, one_pow, one_mul]
  exact p_power_lower hN l hl

/-- Lower bound on the mass of the finite closed-walk measure. -/
theorem closedPathMeasure_lower {δ : ℝ} (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi)
    {N : ℕ} (hn : 6 ≤ N) (he : Even N) :
    (1 + 1 / (N * δ^2)) / 4 ≤ (closedPathMeasure (Real.pi-δ) hb N hn).real Set.univ := by
  have hd : 0 < δ ∧ δ < Real.pi := by constructor <;> linarith [hb.1,hb.2]
  have h := fullStep_trace_lower hd hn he
  rwa [← closedPathMeasure_trace _ hb _ hn, Complex.ofReal_re] at h

/-- Lower bound on the continuum normalization, independent of the marks. -/
theorem heatTrace_lower {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    (1 + 1 / ξ^2) / 4 ≤ (heatTrace calculus rotor x ξ 0).re := by
  rw [(normalization hx hy hξ).1, Complex.ofReal_re]
  apply sum_low_degrees (by positivity) (free_heat_summable (by positivity))
    (fun l => (freeHeat_pos _ l).le)
  intro l hl
  unfold freeHeat
  exact le_trans (by linarith only [hl]) (Real.add_one_le_exp _)

end Pendulum.Spherical
