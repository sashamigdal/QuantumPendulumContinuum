module

public import Spherical.FreeOperator
public import Spherical.Riemann
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Free strong convergence and the successive heat integrals

Strong convergence includes clocks tending to zero, where there is no
Hilbert–Schmidt convergence. The heat evolution is extended by the
identity at negative times, as in `heatOp`.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem heatOp_norm (t : ℝ) : ‖heatOp t‖ ≤ 1 := by
  unfold heatOp
  split
  · exact diag_norm _ _
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)

private theorem heat_coord_bound (t : ℝ) (v : Modes) (i : ℕ) :
    ‖heatOp t v i‖ ≤ ‖v i‖ := by
  unfold heatOp
  split
  next ht =>
    exact diag_mul_le (freeHeat t)
      (fun l => by rw [abs_of_pos (freeHeat_pos t l)]; exact freeHeat_le_one ht l) v i
  · exact le_rfl

private theorem heat_coord (t : ℝ) (v : Modes) (i : ℕ) :
    heatOp t v i = (freeHeat (max t 0) i.sqrt : ℂ) * v i := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, heatOp_apply ht]
  · rw [max_eq_right (not_le.mp ht).le, heatOp, dite_eq_right ht]
    simp [freeHeat]

private theorem coord_strong {α : Type*} {a : Filter α}
    {v : Modes} {x : α → Modes} {y : Modes}
    (hx : ∀ᶠ n in a, ∀ i, ‖x n i‖ ≤ ‖v i‖)
    (hy : ∀ i, ‖y i‖ ≤ ‖v i‖)
    (hc : ∀ i, Tendsto (fun n => x n i) a (𝓝 (y i))) :
    Tendsto x a (𝓝 y) := by
  have hlim (i : ℕ) : Tendsto (fun n => ‖(x n - y) i‖^2) a (𝓝 0) := by
    change Tendsto (fun n => ‖x n i - y i‖^2) a (𝓝 0)
    simpa using ((hc i).sub_const (y i)).norm.pow 2
  have hb : ∀ᶠ n in a, ∀ i, ‖‖(x n - y) i‖^2‖ ≤ 4 * ‖v i‖^2 := by
    filter_upwards [hx] with n hn
    intro i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖x n i - y i‖^2 ≤ _
    have he : ‖x n i - y i‖ ≤ 2 * ‖v i‖ := by
      linarith [norm_sub_le (x n i) (y i), hn i, hy i]
    linarith [pow_le_pow_left₀ (norm_nonneg _) he 2]
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun n i => ‖(x n - y) i‖^2) (g := fun _ => (0:ℝ))
    ((parseval v).summable.mul_left 4) hlim hb
  rw [tsum_zero] at hs
  have he (n : α) : ∑' i, ‖(x n - y) i‖^2 = ‖x n - y‖^2 := (parseval _).tsum_eq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem heatOp_strong (x : Modes) : Continuous (fun t => heatOp t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply coord_strong (v := x) (Eventually.of_forall fun s => heat_coord_bound s x)
    (heat_coord_bound t x)
  intro i
  simp only [heat_coord]
  exact (show Continuous fun s => (freeHeat (max s 0) i.sqrt : ℂ) * x i by
    unfold freeHeat; fun_prop).tendsto t

/-- Joint continuity of the free evolution, even at time zero. -/
theorem heatOp_joint : Continuous (fun z : ℝ × Modes => heatOp z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : Tendsto (fun w : ℝ × Modes => heatOp w.1 z.2) (𝓝 z) (𝓝 (heatOp z.1 z.2)) :=
    ((heatOp_strong z.2).comp continuous_fst).tendsto z
  have h2 : Tendsto (fun w : ℝ × Modes => heatOp w.1 (w.2 - z.2)) (𝓝 z) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (g := fun w : ℝ × Modes => ‖w.2 - z.2‖) (fun _ => norm_nonneg _) (fun w =>
      ((heatOp w.1).le_of_opNorm_le (heatOp_norm w.1) (w.2 - z.2)).trans_eq (one_mul _))
    exact (tendsto_iff_norm_sub_tendsto_zero (f := fun w : ℝ × Modes => w.2)).mp (continuous_snd.tendsto z)
  change Tendsto (fun w : ℝ × Modes => heatOp w.1 w.2) (𝓝 z) (𝓝 (heatOp z.1 z.2))
  simpa only [map_sub, sub_add_cancel, zero_add] using h2.add h1

private theorem scalar_power {δ : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0)) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t)) (l : ℕ) :
    Tendsto (fun n => p l (δ n) ^ (2 * r n)) atTop (𝓝 (freeHeat t l)) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have hd' : Tendsto δ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd, hδ.mono fun n hn => hn.ne'⟩
    have h := (clock.mul ((p_generator l).comp hd')).const_add 1
    rw [zero_mul, add_zero] at h
    rw [show freeHeat 0 l = 1 by simp [freeHeat]]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · filter_upwards [hδ] with n hn
      simp only [Function.comp_apply, pow_mul]
      rw [show (r n:ℝ) * (2 * (δ n)^2) * ((p l (δ n)^2 - 1) / (2 * (δ n)^2)) =
          r n * (p l (δ n)^2 - 1) by field_simp]
      exact one_add_mul_sub_le_pow (by linarith [sq_nonneg (p l (δ n))]) _
    · filter_upwards [hδ, hd.eventually_le_const
        (show 0 < Real.pi/4 by positivity)] with n hn hu
      rw [pow_mul]
      apply pow_le_one₀ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one l _ hn hu)
  · refine free_mode_limit ht hd (clock.congr' ?_) l
    filter_upwards with n
    ring

/-- Strong convergence on every vector, including sequences of times tending
to zero and sequences of bounded powers. -/
theorem step_heat_strong {δ : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0)) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t)) (x : Modes) :
    Tendsto (fun n => ((step (δ n)^2) ^ (r n)) x) atTop (𝓝 (heatOp t x)) := by
  have hu := hd.eventually_le_const (show 0 < Real.pi/4 by positivity)
  apply coord_strong (v := x) _ (heat_coord_bound t x)
  · intro i
    rw [heatOp_apply ht]
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (scalar_power ht hd hδ clock i.sqrt)).mul_const (x i)).congr' ?_
    filter_upwards [hδ,hu] with n hn hn'
    rw [← pow_mul, step_pow_apply _ hn hn']
    rfl
  · filter_upwards [hδ,hu] with n hn hn'
    intro i
    rw [← pow_mul, step_pow_apply _ hn hn', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (p_abs_le_one _ _ hn hn'))

/-- Partial bounded-perturbation expansion with the free evolution as its
zeroth approximation. The operator V includes the sign of the perturbation. -/
def dysonTerm (V : Op) : ℕ → ℝ → Modes → Modes
  | 0, t, x => heatOp t x
  | m+1, t, x => heatOp t x + ∫ u in 0..t, dysonTerm V m (t-u) (V (heatOp u x))

theorem dysonTerm_continuous (V : Op) (m : ℕ) :
    Continuous (fun z : ℝ × Modes => dysonTerm V m z.1 z.2) := by
  induction m with
  | zero => exact heatOp_joint
  | succ m ih =>
    simp only [dysonTerm]
    refine heatOp_joint.add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_fst
    let g := fun z : (ℝ × Modes) × ℝ => (z.1.1 - z.2, V (heatOp z.2 z.1.2))
    have hg : Continuous g :=
      ((continuous_fst.fst).sub continuous_snd).prodMk
        (V.continuous.comp (heatOp_joint.comp (continuous_snd.prodMk continuous_fst.snd)))
    exact ih.comp hg

end Pendulum.Spherical
