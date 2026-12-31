module

public import Spherical.LoopKernel

/-!
# Fourth moments of spherical heat increments

The fourth power of the chordal distance contains just the first three
zonal modes. Evaluating the heat semigroup on these gives an exact
fourth moment. In a loop the longer of the two heat intervals is bounded
uniformly using the return mass at half the total time.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter
open scoped RealInnerProductSpace

private def chord (x : Point) : C(Point,ℂ) :=
  ⟨fun y => ((dist x y ^ 4 : ℝ) : ℂ), by fun_prop⟩

private theorem low_modes (u : ℝ) :
    leg 0 ((1-u)/2) = 1 ∧ leg 1 ((1-u)/2) = u ∧
    leg 2 ((1-u)/2) = (3*u^2-1)/2 := by
  norm_num [leg, Polynomial.shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  simp only [map_ofNat]
  constructor <;> ring

private theorem chord_zonal (x : Point) :
    chord x = (16/3:ℂ) • row x (zonalKernel 0) -
      (8/3:ℂ) • row x (zonalKernel 1) + (8/15:ℂ) • row x (zonalKernel 2) := by
  ext y : 1
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  change ((dist x y ^ 4 : ℝ) : ℂ) = (16/3:ℂ) * zonalKernel 0 (x,y) -
    (8/3:ℂ) * zonalKernel 1 (x,y) + (8/15:ℂ) * zonalKernel 2 (x,y)
  have e : dist x y ^ 2 = 2 - 2*⟪x.val,y.val⟫ := by
    change dist x.val y.val ^ 2 = _
    rw [dist_eq_norm, norm_sub_sq_real, point_norm, point_norm]
    ring
  obtain ⟨e₀,e₁,e₂⟩ := low_modes ⟪x.val,y.val⟫
  rw [show dist x y ^ 4 = (dist x y ^ 2)^2 by ring,e]
  simp only [zonalKernel_apply,e₀,e₁,e₂]
  push_cast
  ring

/-- Fourth chordal moment at time s for the generator Δ/4. -/
theorem K_fourth {s : ℝ} (hs : 0 < s) (x : Point) :
    (∫ y, ‖K s (x,y)‖ * dist x y ^ 4 ∂uniform) =
      (8/3) * (1-Real.exp (-(s/2)))^2 * (2+Real.exp (-(s/2))) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  trans q s (chord x) x
  · apply integral_congr_ae
    filter_upwards with y
    rw [Complex.ofReal_mul, ← K_real hs]
    rfl
  have e₀ : freeHeat s 0 = 1 := by simp [freeHeat]
  have e₁ : freeHeat s 1 = Real.exp (-(s/2)) := by
    unfold freeHeat
    congr 1
    push_cast
    ring
  have e₂ : freeHeat s 2 = (Real.exp (-(s/2)))^3 := by
    unfold freeHeat
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have er (l : ℕ) : row x (zonalKernel l) x = ((2*(l:ℝ)+1:ℝ):ℂ) := zonal_diag l x
  rw [chord_zonal, map_add, map_sub, map_smul, map_smul, map_smul]
  simp only [q_zonal hs, add_apply, sub_apply, smul_apply, smul_eq_mul, er, e₀, e₁, e₂]
  push_cast
  ring

theorem K_fourth_bound {s : ℝ} (hs : 0 < s) (x : Point) :
    (∫ y, ‖K s (x,y)‖ * dist x y ^ 4 ∂uniform) ≤ 2 * s^2 := by
  rw [K_fourth hs]
  have h₁ : Real.exp (-(s/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : 1 - Real.exp (-(s/2)) ≤ s/2 := by linarith [Real.add_one_le_exp (-(s/2))]
  calc
    _ ≤ (8/3:ℝ) * (s/2)^2 * (2+1) := by
      gcongr
    _ = _ := by ring

theorem K_le_mass {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) (x y : Point) :
    ‖K u (x,y)‖ ≤ mass t := by
  refine ((K u).norm_coe_le_norm _).trans ?_
  have h := K_sum (ht.trans_le hu)
  apply le_of_tendsto_of_tendsto' (tendsto_norm.comp h) (free_heat_summable ht).hasSum
  intro A
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freeHeat_pos _ _), mul_comm]
  refine mul_le_mul (zonalKernel_bound _) ?_ (freeHeat_pos _ _).le (by positivity)
  unfold freeHeat
  rw [Real.exp_le_exp]
  gcongr

private theorem bridge_half {s u t : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : t ≤ u) (x : Point) :
    (∫ y, ‖K s (x,y)‖ * ‖K u (y,x)‖ * dist x y ^ 4 ∂uniform) ≤
      2 * mass t * s^2 := by
  calc
    _ ≤ ∫ y, mass t * (‖K s (x,y)‖ * dist x y ^ 4) ∂uniform := by
      refine integral_mono_of_nonneg (.of_forall fun y => by dsimp; positivity)
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
        (.of_forall fun y => ?_)
      dsimp
      rw [← mul_assoc (mass t), mul_comm (mass t)]
      gcongr
      exact K_le_mass ht hu _ _
    _ ≤ mass t * (2 * s^2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (K_fourth_bound hs x) (mass_pos ht).le
    _ = _ := by ring

/-- Unnormalized fourth moment for two observations separated by time s
on a loop of duration T. The bound is uniform in the observation times. -/
theorem bridge_moment {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s < T →
      (∫ x, ∫ y, ‖K s (x,y)‖ * ‖K (T-s) (y,x)‖ * dist x y ^ 4 ∂uniform ∂uniform) ≤ C * s^2 := by
  have ht := half_pos hT
  have hc : 0 ≤ 2 * mass (T/2) := mul_nonneg (by norm_num) (mass_pos ht).le
  refine ⟨_,hc,fun s hs hu => ?_⟩
  let c := 2 * mass (T/2) * s^2
  calc
    _ ≤ ∫ _ : Point, c ∂uniform := by
      refine integral_mono_of_nonneg (.of_forall fun x => integral_nonneg fun y => by positivity)
        (integrable_const _) (.of_forall fun x => ?_)
      dsimp [c]
      rcases le_total s (T/2) with h | h
      · exact bridge_half hs ht (by linarith) x
      · have hv := sub_pos.mpr hu
        simp_rw [K_symm hs x, K_symm hv _ x, mul_comm ‖K s _‖]
        exact (bridge_half hv ht h x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le (by linarith) 2) hc)
    _ = _ := by simp [c]

end Pendulum.Spherical.Loop
