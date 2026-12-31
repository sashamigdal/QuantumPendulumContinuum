module

public import Spherical.TrotterStrong

/-!
# The Lie product formula in Hilbert–Schmidt norm

The spectral envelope for one heat step is its own degree multiplier.
Its powers at times bounded away from zero have summable tails, uniformly
in the number of intervening potential factors. This supplies smoothing
and the high-degree estimate for the two-arc trace argument.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset ContinuousLinearMap

private def heatEnvelope {s : ℝ} (hs : 0 ≤ s) : Envelope where
  d := freeHeat s
  pos := freeHeat_pos s
  unit := freeHeat_le_one hs
  decr := by
    intro i j hij
    simp only [freeHeat, Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff]
    gcongr

private theorem heat_clip {s : ℝ} (hs : 0 ≤ s) : heatOp s = (heatEnvelope hs).clip 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rw [heatOp_apply hs, Envelope.clip, diag_apply, zero_max]
  rfl

private theorem trotter_tests (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    (heatEnvelope hs).Tests j (pairHeat b s ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact (heatEnvelope hs).tests_zero (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      exact le_rfl)
  | succ j ih =>
    rw [pow_succ]
    change (heatEnvelope hs).Tests (j+1) (pairHeat b s ^ j *
      ((Weight.ofC (killing b s)).matrix * heatOp s))
    rw [heat_clip hs, ← mul_assoc]
    exact (heatEnvelope hs).tests_clip ((heatEnvelope hs).tests_right ih (killing_norm b hs))

/-- The same bound as the free trace for time t suffices on every mesh
with elapsed time at least t. -/
theorem trotter_smoothing (b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    {j : ℕ} (hj : t ≤ j * s) :
    HS (pairHeat b s ^ j) ∧ hsNorm (pairHeat b s ^ j) ≤
      ∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat t l := by
  refine (heatEnvelope hs).tests_hs (trotter_tests b hs j) fun N => ?_
  refine (sum_le_sum ?_).trans ((free_heat_summable ht).sum_le_tsum (range N)
    (fun l _ => mul_nonneg (by positivity) (freeHeat_pos _ _).le))
  intro l _
  change freeHeat s l ^ j ≤ _
  rw [freeHeat_pow]
  refine le_trans ?_ (le_mul_of_one_le_left (freeHeat_pos t l).le (by simp))
  simp only [freeHeat, Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff]
  gcongr

private theorem heat_cutoff (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ‖heatOp s ^ k * highModes L‖ ≤ freeHeat s L ^ k := by
  rw [heat_power hs, freeHeat_pow]
  have hk : 0 ≤ (k:ℝ)*s := by positivity
  apply opNorm_le_bound _ (freeHeat_pos _ _).le
  intro v
  have eq : ‖(freeHeat (k*s) L : ℂ) • v‖ = freeHeat (k*s) L * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freeHeat_pos _ _)]
  rw [← eq]
  refine lp.norm_mono (by norm_num) (fun i => ?_)
  change ‖heatOp (k*s) (highModes L v) i‖ ≤ ‖(freeHeat (k*s) L : ℂ) * v i‖
  rw [heatOp_apply hk, highModes_apply]
  simp only [← Nat.sqrt_lt]
  split
  · simp; positivity
  next hi =>
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (freeHeat_pos _ _), abs_of_pos (freeHeat_pos _ _)]
    exact mul_le_mul_of_nonneg_right ((heatEnvelope hk).decr (le_of_not_gt hi)) (norm_nonneg _)

private theorem heat_gap (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hl : (L:ℝ)^2*s ≤ 4) :
    freeHeat s L ≤ 1 - (1/8:ℝ)*(L:ℝ)^2*s := by
  let z := (L:ℝ)^2*s/4
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1 := by unfold z; linarith
  have he : freeHeat s L ≤ Real.exp (-z) := by
    rw [freeHeat, Real.exp_le_exp]
    unfold z
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hs]
  refine he.trans ?_
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hv : 1 - (1/8:ℝ)*(L:ℝ)^2*s = 1-z/2 := by unfold z; ring
  rw [hv]
  nlinarith [mul_nonneg (sub_nonneg.mpr (Real.add_one_le_exp z))
    (show 0 ≤ 1-z/2 by linarith)]

private def dt (t : ℝ) (n : ℕ) : ℝ := t / ((n:ℝ)+1)

private theorem dt_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < dt t n := by
  unfold dt
  positivity

private theorem dt_zero (t : ℝ) : Tendsto (dt t) atTop (𝓝 0) := by
  unfold dt
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t

private theorem dt_clock (t : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ) * dt t n = t := by
  rw [Nat.cast_add, Nat.cast_one, dt, mul_div_cancel₀ _ (by positivity)]

private def trotterArc (b : ℝ) {t : ℝ} (ht : 0 < t) : Arc calculus :=
  let h := heatDefect_strong b (dt_zero t) (.of_forall (dt_pos ht))
  { P := fun n => pairHeat b (dt t n)
    R := fun n => heatOp (dt t n)
    r := fun n => n+1
    τ := dt t
    K := rotor b t
    a := t
    b := t
    c := |h.bound.choose|
    g := 1/8
    M := ∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (t/2) l
    ha := ht
    hc := abs_nonneg _
    hg := by norm_num
    hM := le_trans zero_le_one (free_trace_ge_one (half_pos ht))
    large := tendsto_add_atTop_nat 1
    scale := .of_forall fun n => ⟨(dt_pos ht n).le,(dt_clock t n).ge,(dt_clock t n).le⟩
    pair := by
      filter_upwards [h.bound.choose_spec] with n hn
      have hp := dt_pos ht n
      refine ⟨pairHeat_norm b hp.le, heatOp_norm _, ?_⟩
      rw [heat_decompose b hp, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hp.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) hp.le
    free := by
      intro L _
      have hh := (dt_zero t).const_mul ((L:ℝ)^2)
      rw [mul_zero] at hh
      filter_upwards [hh.eventually_le_const (show (0:ℝ) < 4 by norm_num)] with n hn
      exact ⟨_, (freeHeat_pos _ _).le, heat_gap L (dt_pos ht n).le hn,
        heat_cutoff L (dt_pos ht n).le⟩
    smoothing := .of_forall fun n j hj => by
      have hnj : ((n+1:ℕ):ℝ) ≤ 2 * j := by exact_mod_cast hj
      refine trotter_smoothing b (dt_pos ht n).le (half_pos ht) ?_
      linarith [dt_clock t n, mul_le_mul_of_nonneg_right hnj (dt_pos ht n).le]
    heat := (rotor_hs b ht).1
    test := fun i =>
      { v := fun n j => (pairHeat b (dt t n) ^ j) (basis i)
        d := fun _ => 0
        initial := fun n => by rw [pow_zero]; rfl
        localError := .of_forall fun n j _ => by
          rw [pow_succ', mul_apply_eq_comp, sub_self, norm_zero]
        small := by simp
        endTime := trotter_strong b (dt_zero t) (.of_forall (dt_pos ht)) ht.le
          (r := fun n => n+1) (tendsto_const_nhds.congr' (.of_forall
            fun n => (dt_clock t n).symm)) _ } }

/-- Lie product convergence in the Hilbert–Schmidt norm. -/
theorem trotter_limit (b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ᶠ n : ℕ in atTop, HS (pairHeat b (t / ((n:ℝ)+1)) ^ (n+1))) ∧
    Tendsto (fun n : ℕ => hsNorm (pairHeat b (t / ((n:ℝ)+1)) ^ (n+1) - rotor b t))
      atTop (𝓝 0) := by
  refine ⟨.of_forall fun n => ?_, Pendulum.block (trotterArc b ht)⟩
  exact (trotter_smoothing b (dt_pos ht n).le ht (dt_clock t n).ge).1

/-- The two intervals may carry different lengths and different fields. -/
theorem trotter_trace (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n : ℕ => form (pairHeat a (s / ((n:ℝ)+1)) ^ (n+1))
      (pairHeat b (t / ((n:ℝ)+1)) ^ (n+1))) atTop (𝓝 (form (rotor a s) (rotor b t))) := by
  have h := Pendulum.two_arcs (trotterArc a hs) (trotterArc b ht) identity_mark
  simp only [word, one_mul] at h
  exact h

end Pendulum.Spherical
