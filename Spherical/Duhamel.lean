module

public import Spherical.DysonOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Identification of the limiting contraction by Duhamel's equation

For any nonnegative time s, round s down to the nearest multiple of
the pair time. The resulting discrete powers control the continuous
Dyson tail uniformly on bounded time intervals. This both gives strong
continuity and justifies the limit inside the integral equation.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory

theorem heatOp_initial_eq (x : Modes) : heatOp 0 x = x := by
  apply lp.ext
  funext i
  simp [heatOp_apply le_rfl, freeHeat]

theorem dysonOp_initial (V : Op) (x : Modes) : dysonOp V 0 x = x := by
  have h (m : ℕ) (y : Modes) : dysonTerm V m 0 y = y := by
    cases m <;> simp [dysonTerm, heatOp_initial_eq]
  have h' (y : Modes) : dysonLimit V 0 y = y := by
    unfold dysonLimit
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr'
      (Eventually.of_forall fun m => (h m y).symm))
  unfold dysonOp
  have he : ∃ B : Op, ‖B‖ ≤ 1 ∧ ∀ y, B y = dysonLimit V 0 y :=
    ⟨heatOp 0, heatOp_norm _, fun y => (heatOp_initial_eq y).trans (h' y).symm⟩
  rw [dite_eq_left he]
  exact (he.choose_spec.2 x).trans (h' x)

variable {δ : ℕ → ℝ} {P D : ℕ → Op} {V : Op} {C t : ℝ}

/-- The floor clock gives a single sequence of discrete walks for every time. -/
theorem floor_clock (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ht : 0 ≤ t) :
    Tendsto (fun n => (⌊t / (2 * (δ n)^2)⌋₊ : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t) := by
  have hh : Tendsto (fun n => 2 * (δ n)^2) atTop (𝓝 0) := by
    simpa using (hd.pow 2).const_mul 2
  have h := hh.const_sub t
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with n hn
    have e := (div_lt_iff₀ (show 0 < 2 * (δ n)^2 by positivity)).mp
      (Nat.lt_floor_add_one (t / (2 * (δ n)^2)))
    linarith only [e]
  · filter_upwards [hp] with n hn
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

section

variable (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))

include hd hp hP hD he hv

theorem dysonOp_series (ht : 0 ≤ t) (x : Modes) :
    Tendsto (fun m => dysonTerm V m t x) atTop (𝓝 (dysonOp V t x)) := by
  let r := fun n => ⌊t / (2 * (δ n)^2)⌋₊
  exact (dysonOp_expansion (r := r) hd hp hP hD he hv ht (floor_clock hd hp ht) x).2

/-- The continuous Dyson tail in operator norm acting on a vector. -/
theorem dysonOp_tail (ht : 0 ≤ t) (m : ℕ) (x : Modes) :
    ‖dysonOp V t x - dysonTerm V m t x‖ ≤
      (t*C)^(m+1) / (m+1).factorial * ‖x‖ := by
  let r := fun n => ⌊t / (2 * (δ n)^2)⌋₊
  have hc : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t) := floor_clock hd hp ht
  have h₁ := dysonOp_strong hd hp hP hD he hv ht hc x
  have h₂ := discrete_limit hd hp hP hD he hv ht hc (tendsto_const_nhds (x := x)) m
  apply le_of_tendsto (h₁.sub h₂).norm
  filter_upwards [hP, hD, he, hp] with n hn hb he' hp'
  have htime : (r n : ℝ) * (2 * (δ n)^2) ≤ t :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  exact discrete_tail hn (power_bound (step_norm _) _) he' (by positivity) hb _ _ _ htime

theorem dysonOp_uniform {B : ℝ} (x : Modes) :
    TendstoUniformlyOn (fun m s => dysonTerm V m s x) (fun s => dysonOp V s x)
      atTop (Icc 0 B) := by
  obtain ⟨n,hn⟩ := hD.exists
  have hC := (norm_nonneg _).trans hn
  have hh := ((FloorSemiring.tendsto_pow_div_factorial_atTop (B*C)).comp
    (tendsto_add_atTop_nat 1)).mul_const ‖x‖
  rw [zero_mul] at hh
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hh.eventually_lt_const hε] with m hm
  intro s hs
  rw [dist_eq_norm]
  apply (dysonOp_tail hd hp hP hD he hv hs.1 m x).trans_lt
  apply lt_of_le_of_lt _ hm
  simp only [Function.comp_apply]
  have := hs.1
  have := hs.2
  gcongr

/-- Strong continuity, with the right-hand limit at time zero. -/
theorem dysonOp_continuous (x : Modes) : ContinuousOn (fun s => dysonOp V s x) (Ici 0) := by
  intro s hs
  have hc : ContinuousOn (fun u => dysonOp V u x) (Icc 0 (s+1)) := by
    apply (dysonOp_uniform hd hp hP hD he hv x).continuousOn
    apply Eventually.frequently
    exact Eventually.of_forall fun m => ((dysonTerm_continuous V m).comp
      (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
  have hu : s < s+1 := by linarith
  apply (hc s ⟨hs, hu.le⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hu))

/-- Duhamel's formula, with V on the left of the free evolution in the
integrand. In the rotor application V carries the negative sign of the
potential in the evolution generator. -/
theorem dysonOp_duhamel (ht : 0 ≤ t) (x : Modes) :
    dysonOp V t x = heatOp t x + ∫ u in 0..t, dysonOp V (t-u) (V (heatOp u x)) := by
  let F := fun m u => dysonTerm V m (t-u) (V (heatOp u x))
  let f := fun u => dysonOp V (t-u) (V (heatOp u x))
  have hc (m : ℕ) : Continuous (F m) :=
    (dysonTerm_continuous V m).comp
      ((continuous_const.sub continuous_id).prodMk (V.continuous.comp (heatOp_strong x)))
  have hb : ∀ᶠ m in atTop, ∀ᵐ u : ℝ, u ∈ uIoc 0 t → ‖F m u‖ ≤ 2 * (‖V‖ * ‖x‖) := by
    have hC := (norm_nonneg _).trans hD.exists.choose_spec
    have hh := (FloorSemiring.tendsto_pow_div_factorial_atTop (t*C)).comp
      (tendsto_add_atTop_nat 1)
    filter_upwards [hh.eventually_le_const zero_lt_one] with m hm
    apply Eventually.of_forall
    intro u hu
    rw [uIoc_of_le ht] at hu
    have htu : 0 ≤ t-u := sub_nonneg.mpr hu.2
    have hle : ((t-u)*C)^(m+1) / (m+1).factorial ≤ 1 := by
      refine le_trans ?_ hm
      simp only [Function.comp_apply]
      have h₀ := hu.1
      have h₁ : t-u ≤ t := by linarith
      gcongr
    let y := V (heatOp u x)
    have ht' := (dysonOp_tail hd hp hP hD he hv htu m y).trans
      (mul_le_of_le_one_left (norm_nonneg _) hle)
    have hc' := contraction (dysonOp_norm V (t-u)) y
    have hy : ‖y‖ ≤ ‖V‖ * ‖x‖ :=
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (contraction (heatOp_norm u) x)
        (norm_nonneg _))
    change ‖dysonTerm V m (t-u) y‖ ≤ _
    rw [norm_sub_rev] at ht'
    linarith only [norm_sub_norm_le (dysonTerm V m (t-u) y) (dysonOp V (t-u) y), ht', hc', hy]
  have hi : Tendsto (fun m => ∫ u in 0..t, F m u) atTop (𝓝 (∫ u in 0..t, f u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * (‖V‖ * ‖x‖))
      (Eventually.of_forall fun m => (hc m).aestronglyMeasurable) hb
      (continuous_const.intervalIntegrable _ _) (Eventually.of_forall ?_)
    intro u hu
    rw [uIoc_of_le ht] at hu
    exact dysonOp_series hd hp hP hD he hv (sub_nonneg.mpr hu.2) (V (heatOp u x))
  refine tendsto_nhds_unique_of_eventuallyEq
    ((dysonOp_series hd hp hP hD he hv ht x).comp (tendsto_add_atTop_nat 1))
    (hi.const_add (heatOp t x)) ?_
  apply Eventually.of_forall
  intro m
  simp only [Function.comp_apply, dysonTerm, F]

end

private theorem integrable_duhamel {K : ℝ → Op}
    (hk : ∀ s, 0 ≤ s → ‖K s‖ ≤ 1)
    (hc : ∀ y : Modes, ContinuousOn (fun s => K s y) (Ici 0))
    (ht : 0 ≤ t) (V : Op) (x : Modes) :
    IntervalIntegrable (fun u => K (t-u) (V (heatOp u x))) volume 0 t := by
  apply ContinuousOn.intervalIntegrable_of_Icc ht
  intro u hu
  let y := fun v => V (heatOp v x)
  have hy : Continuous y := V.continuous.comp (heatOp_strong x)
  have ht' : Tendsto (fun v => t-v) (𝓝[Icc 0 t] u) (𝓝[Ici 0] (t-u)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact sub_nonneg.mpr hv.2
  have h₁ := (hc (y u) (t-u) (sub_nonneg.mpr hu.2)).tendsto.comp ht'
  have h₂ : Tendsto (fun v => K (t-v) (y v - y u)) (𝓝[Icc 0 t] u) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (hy.continuousWithinAt.tendsto))
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact contraction (hk _ (sub_nonneg.mpr hv.2)) _
  change Tendsto (fun v => K (t-v) (y v)) _ (𝓝 (K (t-u) (y u)))
  simpa only [zero_add, Function.comp_apply, map_sub, sub_add_cancel] using h₂.add h₁

/-- Each strongly continuous contractive solution of the Duhamel equation
is approximated by the same iterates, with a factorial remainder. -/
theorem duhamel_remainder {K : ℝ → Op}
    (hk : ∀ s, 0 ≤ s → ‖K s‖ ≤ 1)
    (hc : ∀ y : Modes, ContinuousOn (fun s => K s y) (Ici 0))
    (heq : ∀ s, 0 ≤ s → ∀ y : Modes,
      K s y = heatOp s y + ∫ u in 0..s, K (s-u) (V (heatOp u y)))
    (ht : 0 ≤ t) (m : ℕ) (x : Modes) :
    ‖K t x - dysonTerm V m t x‖ ≤ 2 * (t*‖V‖)^m / m.factorial * ‖x‖ := by
  induction m generalizing t x with
  | zero =>
    rw [dysonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith only [norm_sub_le (K t x) (heatOp t x), contraction (hk t ht) x,
      contraction (heatOp_norm t) x]
  | succ m ih =>
    have hF : Continuous (fun u => dysonTerm V m (t-u) (V (heatOp u x))) :=
      (dysonTerm_continuous V m).comp
        ((continuous_const.sub continuous_id).prodMk (V.continuous.comp (heatOp_strong x)))
    rw [heq t ht, dysonTerm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (integrable_duhamel hk hc ht V x) (hF.intervalIntegrable _ _)]
    let a := 2 * ‖V‖^(m+1) / m.factorial * ‖x‖
    calc
      _ ≤ ∫ u in 0..t, a * (t-u)^m := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall ?_)
          ((show Continuous fun u => a * (t-u)^m by fun_prop).intervalIntegrable _ _)
        intro u hu
        have htu := sub_nonneg.mpr hu.2
        refine (ih htu (V (heatOp u x))).trans ?_
        have hy := (V.le_opNorm (heatOp u x)).trans
          (mul_le_mul_of_nonneg_left (contraction (heatOp_norm u) x) (norm_nonneg V))
        refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤
          2 * ((t-u)*‖V‖)^m / m.factorial)).trans_eq ?_
        unfold a
        rw [mul_pow, pow_succ]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^m), sub_self, sub_zero,
          integral_pow, zero_pow (by omega : m+1 ≠ 0), sub_zero, Nat.factorial_succ]
        unfold a
        push_cast
        rw [mul_pow]
        field_simp

/-- Uniqueness among strongly continuous contraction families. No
approximating walk is needed for this implication. -/
theorem duhamel_unique {K : ℝ → Op}
    (hk : ∀ s, 0 ≤ s → ‖K s‖ ≤ 1)
    (hc : ∀ y : Modes, ContinuousOn (fun s => K s y) (Ici 0))
    (heq : ∀ s, 0 ≤ s → ∀ y : Modes,
      K s y = heatOp s y + ∫ u in 0..s, K (s-u) (V (heatOp u y)))
    (ht : 0 ≤ t) : K t = dysonOp V t := by
  have h (x : Modes) : K t x = dysonLimit V t x := by
    unfold dysonLimit
    symm
    apply Tendsto.limUnder_eq
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hb := ((FloorSemiring.tendsto_pow_div_factorial_atTop (t*‖V‖)).const_mul 2).mul_const ‖x‖
    rw [mul_zero, zero_mul] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    apply Eventually.of_forall
    intro m
    rw [dist_comm, dist_eq_norm, ← mul_div_assoc]
    exact duhamel_remainder hk hc heq ht m x
  have hm : ∃ B : Op, ‖B‖ ≤ 1 ∧ ∀ x, B x = dysonLimit V t x := ⟨K t, hk t ht, h⟩
  rw [dysonOp, dite_eq_left hm]
  exact ContinuousLinearMap.ext fun x => (h x).trans (hm.choose_spec.2 x).symm

end Pendulum.Spherical
