module

public import Spherical.Bound
public import Spherical.Modes
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The free spherical step on all harmonic modes

The multiplier on the full degree-l space is Pₗ(cos δ). Only the range
0 < δ ≤ π/4 is needed. Extending the step by the identity elsewhere gives
a total function continuous at zero in the strong operator topology.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap

/-- Projection onto degrees at least L. -/
def highModes (L : ℕ) : Op := 1 - lowModes L

theorem highModes_apply (L : ℕ) (v : Modes) (i : ℕ) :
    highModes L v i = if i < L * L then 0 else v i := by
  change v i - lowModes L v i = _
  rw [lowModes_apply]
  split <;> simp

theorem highModes_norm (L : ℕ) : ‖highModes L‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  refine lp.norm_mono (by norm_num) (fun i => ?_)
  rw [highModes_apply]
  split <;> simp

/-- Spherical step in the spectral representation. -/
def step (δ : ℝ) : Op :=
  if h : 0 < δ ∧ δ ≤ Real.pi/4 then
    diag (fun l => p l δ) (fun l => p_abs_le_one l δ h.1 h.2)
  else 1

theorem step_norm (δ : ℝ) : ‖step δ‖ ≤ 1 := by
  unfold step
  split
  · exact diag_norm _ _
  · exact opNorm_le_bound _ zero_le_one (fun v => by simp)

theorem step_apply (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) (v : Modes) (i : ℕ) :
    step δ v i = (p i.sqrt δ : ℂ) * v i := by
  rw [step, dite_eq_left (And.intro hδ hd), diag_apply]

theorem step_pow_apply (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (k : ℕ) (v : Modes) (i : ℕ) :
    (step δ ^ k) v i = ((p i.sqrt δ ^ k : ℝ) : ℂ) * v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, step_apply _ hδ hd, ih, pow_succ',
      Complex.ofReal_mul, mul_assoc]

private theorem step_coord_limit (v : Modes) (i : ℕ) :
    Tendsto (fun δ => step δ v i) (𝓝 0) (𝓝 (v i)) := by
  have hh : Tendsto (fun δ => (p i.sqrt δ : ℂ) * v i) (𝓝 0) (𝓝 (v i)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (p_tendsto i.sqrt)).mul_const (v i)
  have h := Tendsto.if (p := fun δ : ℝ => 0 < δ ∧ δ ≤ Real.pi/4)
    (hh.mono_left inf_le_left) (tendsto_const_nhds.mono_left inf_le_left)
  refine h.congr' (Eventually.of_forall fun δ => ?_)
  unfold step
  dsimp only
  split_ifs <;> rfl

private theorem step_coord_bound (v : Modes) (δ : ℝ) (i : ℕ) :
    ‖(step δ v - v) i‖^2 ≤ 4 * ‖v i‖^2 := by
  have h : ‖step δ v i‖ ≤ ‖v i‖ := by
    unfold step
    split
    next h => exact diag_mul_le (fun l => p l δ) (fun l => p_abs_le_one l δ h.1 h.2) v i
    · exact le_rfl
  change ‖step δ v i - v i‖^2 ≤ _
  have hh : ‖step δ v i - v i‖ ≤ 2 * ‖v i‖ := by
    linarith [norm_sub_le (step δ v i) (v i)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2]

/-- Convergence on every vector by dominated convergence of squared coordinates. -/
theorem step_strong (v : Modes) : Tendsto (fun δ => step δ v) (𝓝 0) (𝓝 v) := by
  have hlim (i : ℕ) : Tendsto (fun δ => ‖(step δ v - v) i‖^2) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun δ => ‖step δ v i - v i‖^2) (𝓝 0) (𝓝 0)
    simpa using ((step_coord_limit v i).sub_const (v i)).norm.pow 2
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun δ i => ‖(step δ v - v) i‖^2) (g := fun _ => (0:ℝ))
    ((parseval v).summable.mul_left 4) hlim
    (Eventually.of_forall fun δ i => by simpa using step_coord_bound v δ i)
  rw [tsum_zero] at hs
  have he (δ : ℝ) : ∑' i, ‖(step δ v - v) i‖^2 = ‖step δ v - v‖^2 := (parseval _).tsum_eq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem step_mark (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0)) : Mark (fun n => step (δ n)) :=
  ⟨Eventually.of_forall fun n => step_norm (δ n), fun v => (step_strong v).comp hd⟩

/-- The high-degree contraction holds simultaneously for every power. -/
theorem step_cutoff (L : ℕ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (hs : L * δ ≤ 1) (k : ℕ) :
    ‖(step δ ^ 2) ^ k * highModes L‖ ≤ (1 - gap * (L:ℝ)^2 * δ^2)^k := by
  let u := 1 - gap * (L:ℝ)^2 * δ^2
  have hu : 0 ≤ u := (sq_nonneg _).trans (p_cutoff L L δ hδ hd le_rfl hs)
  apply opNorm_le_bound _ (pow_nonneg hu k)
  intro v
  have eq : ‖((u^k : ℝ) : ℂ) • v‖ = u^k * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu _)]
  rw [← eq]
  refine lp.norm_mono (by norm_num) (fun i => ?_)
  change ‖((step δ ^ 2) ^ k) (highModes L v) i‖ ≤ ‖((u^k : ℝ) : ℂ) * v i‖
  rw [← pow_mul, step_pow_apply _ hδ hd, highModes_apply]
  simp only [← Nat.sqrt_lt]
  split
  · simp; positivity
  next hi =>
    rw [pow_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _),
      abs_of_nonneg (pow_nonneg hu _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (p_cutoff _ _ _ hδ hd (le_of_not_gt hi) hs) _)
      (norm_nonneg _)

theorem step_free (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (L : ℕ) (_hL : 2 ≤ L) :
    ∀ᶠ n in atTop, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 - gap * (L:ℝ)^2 * (δ n)^2 ∧
      ∀ k : ℕ, ‖(step (δ n) ^ 2) ^ k * highModes L‖ ≤ u^k := by
  have hl : Tendsto (fun n => (L:ℝ) * δ n) atTop (𝓝 0) := by
    simpa using hd.const_mul (L:ℝ)
  filter_upwards [hδ, hd.eventually_le_const (show 0 < Real.pi/4 by positivity),
    hl.eventually_le_const zero_lt_one] with n hn h₁ h₂
  exact ⟨_, (sq_nonneg _).trans (p_cutoff L L _ hn h₁ le_rfl h₂), le_rfl,
    step_cutoff L _ hn h₁ h₂⟩

end Pendulum.Spherical
