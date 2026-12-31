module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

/-!
# Moving-grid Riemann sums

The integrand may depend on both the mesh and the grid index. Only a
common eventual bound and convergence at interior times are needed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def cell (h : ℝ) (v : ℕ → E) (i : ℕ) :=
  (Set.Ico ((i:ℝ)*h) (((i:ℝ)+1)*h)).indicator (fun _ => v i)

private def stairs (h : ℝ) (r : ℕ) (v : ℕ → E) (u : ℝ) :=
  ∑ i ∈ range r, cell h v i u

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem cell_integrable (h : ℝ) (v : ℕ → E) (i : ℕ) :
    Integrable (cell h v i) volume :=
  (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)

private theorem stairs_integral {h : ℝ} (hh : 0 < h) (r : ℕ) (v : ℕ → E) :
    (∫ u, stairs h r v u) = h • ∑ i ∈ range r, v i := by
  unfold stairs
  rw [integral_finsetSum _ (fun i _ => cell_integrable h v i), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cell, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le (by linarith), show ((i:ℝ)+1)*h - i*h = h by ring]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem stairs_value {h : ℝ} (hh : 0 < h) (r : ℕ) (v : ℕ → E) (u : ℝ) :
    stairs h r v u = if u ∈ Set.Ico 0 ((r:ℝ)*h) then v ⌊u/h⌋₊ else 0 := by
  unfold stairs
  split
  next hu =>
    have hd := div_nonneg hu.1 hh.le
    have hi : ⌊u/h⌋₊ ∈ range r := mem_range.mpr ((Nat.floor_lt hd).mpr
      ((div_lt_iff₀ hh).mpr hu.2))
    rw [sum_eq_single_of_mem _ hi, cell, Set.indicator_of_mem]
    · exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le hd),
        (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩
    · intro j _ hj
      apply Set.indicator_of_notMem
      intro hx
      exact hj ((Nat.floor_eq_iff hd).mpr
        ⟨(le_div_iff₀ hh).mpr hx.1, (div_lt_iff₀ hh).mpr hx.2⟩).symm
  next hu =>
    apply sum_eq_zero
    intro j hj
    apply Set.indicator_of_notMem
    intro hx
    have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast (mem_range.mp hj : j + 1 ≤ r)
    exact hu ⟨(mul_nonneg (Nat.cast_nonneg j) hh.le).trans hx.1,
      hx.2.trans_le (mul_le_mul_of_nonneg_right hj' hh.le)⟩

private theorem ae_not_point (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a := by
  rw [ae_iff]
  simp

/-- Bounded moving-grid sums converge to the integral whenever the samples
converge along every admissible sequence of interior grid points. -/
theorem riemann_limit {h : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < h n)
    (hc : Tendsto (fun n => (r n : ℝ) * h n) atTop (𝓝 t)) (ht : 0 ≤ t)
    (f : ℝ → E) (g : ℕ → ℕ → E) (_hf : ContinuousOn f (Set.Icc 0 t))
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i : ℕ, i < r n → ‖g n i‖ ≤ C)
    (hg : ∀ u ∈ Set.Ioo 0 t, ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n < r n) →
      Tendsto (fun n => (i n : ℝ) * h n) atTop (𝓝 u) →
      Tendsto (fun n => g n (i n)) atTop (𝓝 (f u))) :
    Tendsto (fun n => h n • ∑ i ∈ range (r n), g n i) atTop (𝓝 (∫ u in 0..t, f u)) := by
  obtain ⟨C,hC⟩ := hb
  let F := fun n => stairs (h n) (r n) (g n)
  let B := (Set.Ico 0 (t+1)).indicator (fun _ => |C|)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) volume :=
    Eventually.of_forall fun n =>
      (integrable_finsetSum (range (r n)) (fun i _ => cell_integrable (h n) (g n) i)).1
  have hbi : Integrable B volume := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have hdom : ∀ᶠ n in atTop, ∀ᵐ u, ‖F n u‖ ≤ B u := by
    filter_upwards [hp,hC,hc.eventually_lt_const (by linarith : t < t+1)] with n hn hcn ht'
    filter_upwards with u
    rw [show F n u = _ from stairs_value hn (r n) (g n) u]
    split
    next hu =>
      have hi : ⌊u/h n⌋₊ < r n :=
        (Nat.floor_lt (div_nonneg hu.1 hn.le)).mpr ((div_lt_iff₀ hn).mpr hu.2)
      rw [show B u = |C| from Set.indicator_of_mem (show u ∈ Set.Ico 0 (t+1)
        from ⟨hu.1, hu.2.trans ht'⟩) _]
      exact (hcn _ hi).trans (le_abs_self _)
    next =>
      rw [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hlim : ∀ᵐ u, Tendsto (fun n => F n u) atTop (𝓝 ((Set.Ico 0 t).indicator f u)) := by
    filter_upwards [ae_not_point 0, ae_not_point t] with u hu hut
    rcases lt_or_gt_of_ne hu with hneg|hpos
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ico 0 t => hneg.not_ge h.1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp] with n hn
      rw [show F n u = _ from stairs_value hn (r n) (g n) u,
        ite_eq_right (fun h => hneg.not_ge h.1)]
    rcases lt_or_gt_of_ne hut with hlt|hgt
    · rw [Set.indicator_of_mem (show u ∈ Set.Ico 0 t from ⟨hpos.le,hlt⟩)]
      let i := fun n => ⌊u/h n⌋₊
      have hi : ∀ᶠ n in atTop, i n < r n := by
        filter_upwards [hp, hc.eventually_const_lt hlt] with n hn hn'
        exact (Nat.floor_lt (div_nonneg hpos.le hn.le)).mpr ((div_lt_iff₀ hn).mpr hn')
      have hu' : Tendsto (fun n => (i n : ℝ) * h n) atTop (𝓝 u) := by
        have hs := hh.const_sub u
        rw [sub_zero] at hs
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
        · filter_upwards [hp] with n hn
          have hl : u < ((i n : ℝ) + 1) * h n := (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one _)
          linarith
        · filter_upwards [hp] with n hn
          exact (le_div_iff₀ hn).mp (Nat.floor_le (div_nonneg hpos.le hn.le))
      refine (hg u ⟨hpos,hlt⟩ i hi hu').congr' ?_
      filter_upwards [hp, hc.eventually_const_lt hlt] with n hn hn'
      rw [show F n u = _ from stairs_value hn (r n) (g n) u,
        ite_eq_left (show u ∈ Set.Ico 0 ((r n:ℝ)*h n) from ⟨hpos.le,hn'⟩)]
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ico 0 t => h.2.not_ge hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp, hc.eventually_lt_const hgt] with n hn hn'
      rw [show F n u = _ from stairs_value hn (r n) (g n) u, ite_eq_right (fun h => h.2.not_ge hn'.le)]
  have hs := tendsto_integral_filter_of_dominated_convergence B hm hdom hbi hlim
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht] at hs
  refine hs.congr' ?_
  filter_upwards [hp] with n hn
  exact stairs_integral hn _ _

end Pendulum.Spherical
