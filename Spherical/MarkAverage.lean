module

public import Spherical.Riemann
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integration over the separation of the marks

Partition the open unit interval into cells of length 1/N, setting the
sample to zero in the first cell. Convergence along moving integer marks
then implies pointwise convergence in the interior. This argument also
allows an inverse square-root singularity at either endpoint.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

private def markCell (N m : ℕ) : Set ℝ := Set.Ico ((m:ℝ) / N) (((m:ℝ)+1) / N)

private def markStep (N : ℕ) (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Ico 1 N, (markCell N m).indicator (fun _ => f m) x

private theorem markCell_subset {N m : ℕ} (hm : m ∈ Ico 1 N) :
    markCell N m ⊆ Set.Ioo 0 1 := by
  obtain ⟨hp,hlt⟩ := mem_Ico.mp hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  intro x hx
  exact ⟨lt_of_lt_of_le (by positivity) hx.1, hx.2.trans_le ((div_le_one hn).mpr
    (by exact_mod_cast (hlt : m+1 ≤ N)))⟩

private theorem markCell_integrable (N m : ℕ) (z : ℂ) :
    IntegrableOn ((markCell N m).indicator (fun _ => z)) (Set.Ioo 0 1) :=
  ((integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)).integrableOn

private theorem markStep_integral (N : ℕ) (f : ℕ → ℂ) :
    (∫ x in Set.Ioo (0:ℝ) 1, markStep N f x) = (∑ m ∈ Ico 1 N, f m) / (N:ℂ) := by
  unfold markStep
  rw [integral_finsetSum _ (fun m _ => markCell_integrable N m (f m)), Finset.sum_div]
  refine sum_congr rfl fun m hm => ?_
  rw [setIntegral_indicator (show MeasurableSet (markCell N m) from measurableSet_Ico),
    Set.inter_eq_self_of_subset_right (markCell_subset hm), setIntegral_const,
    markCell, Real.volume_real_Ico_of_le (by gcongr; linarith), ← sub_div,
    add_sub_cancel_left, Complex.real_smul]
  push_cast
  ring

private theorem markCell_iff {N : ℕ} (hn : 0 < (N:ℝ)) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x ∈ markCell N m ↔ ⌊x*N⌋₊ = m := by
  rw [Nat.floor_eq_iff (by positivity)]
  exact and_congr (div_le_iff₀ hn) (lt_div_iff₀ hn)

private theorem markStep_value {N : ℕ} (hn : 0 < (N:ℝ)) (f : ℕ → ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    markStep N f x = if 1 ≤ ⌊x*N⌋₊ then f ⌊x*N⌋₊ else 0 := by
  have hl := (Nat.floor_lt (mul_nonneg hx.1.le hn.le)).mpr (mul_lt_of_lt_one_left hn hx.2)
  unfold markStep
  split
  next hm =>
    rw [sum_eq_single_of_mem _ (mem_Ico.mpr ⟨hm,hl⟩),
      Set.indicator_of_mem ((markCell_iff hn hx.1 _).mpr rfl)]
    intro i _ hi
    exact Set.indicator_of_notMem (mt (markCell_iff hn hx.1 i).mp (Ne.symm hi)) _
  next hm =>
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    rw [markCell_iff hn hx.1]
    exact fun he => hm (he.symm ▸ (mem_Ico.mp hi).1)

variable {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {F : ℝ → ℂ} {C : ℝ}

theorem mark_floor_limit (hN : Tendsto N atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (⌊x*N n⌋₊ : ℝ) / N n) atTop (𝓝 x) := by
  have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn).const_sub x
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hp
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hp
    exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hx.le hp.le))

private theorem mark_average_of_bound (hN : Tendsto N atTop atTop)
    {B : ℝ → ℝ} (hi : IntegrableOn B (Set.Ioo 0 1)) (hp : ∀ x ∈ Set.Ioo 0 1, 0 ≤ B x)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m < N n → ∀ x ∈ markCell (N n) m, ‖f n m‖ ≤ B x)
    (hf : ∀ x : ℝ, 0 < x → x < 1 → ∀ m : ℕ → ℕ,
      Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x) →
      Tendsto (fun n => f n (m n)) atTop (𝓝 (F x))) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), f n m) / (N n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, F x)) := by
  have hpos : ∀ᶠ n in atTop, 0 < (N n:ℝ) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    positivity
  simp_rw [← markStep_integral]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi ?_
  · exact Eventually.of_forall fun n =>
      (integrable_finsetSum _ (fun m _ => markCell_integrable (N n) m (f n m))).1
  · filter_upwards [hpos,hb] with n hn hn'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [markStep_value hn _ hx]
    split
    next hm =>
      exact hn' _ hm ((Nat.floor_lt (mul_nonneg hx.1.le hn.le)).mpr
        (mul_lt_of_lt_one_left hn hx.2)) _ ((markCell_iff hn hx.1 _).mpr rfl)
    · rw [norm_zero]
      exact hp _ hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hm := mark_floor_limit hN hx.1
    refine (hf _ hx.1 hx.2 _ hm).congr' ?_
    filter_upwards [hpos, hm.eventually_const_lt hx.1] with n hn hv
    have hl : 1 ≤ ⌊x*N n⌋₊ := by
      by_contra! h
      rw [show ⌊x*N n⌋₊ = 0 by omega, Nat.cast_zero, zero_div] at hv
      exact lt_irrefl _ hv
    rw [markStep_value hn _ hx, ite_eq_left hl]

/-- Every interior mark contributes one cell of width 1/N. -/
theorem mark_average (hN : Tendsto N atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m < N n → ‖f n m‖ ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x < 1 → ∀ m : ℕ → ℕ,
      Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x) →
      Tendsto (fun n => f n (m n)) atTop (𝓝 (F x))) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), f n m) / (N n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, F x)) :=
  mark_average_of_bound hN (B := fun _ => |C|) (integrableOn_const measure_Ioo_lt_top.ne)
    (fun _ _ => abs_nonneg _) (hb.mono fun _ hn m hm hl _ _ => (hn m hm hl).trans
      (le_abs_self C)) hf

private theorem inverse_sqrt_integrable :
    IntegrableOn (fun x => 1 / Real.sqrt x) (Set.Ioo (0:ℝ) 1) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
    (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))
  refine h.congr_fun ?_ measurableSet_Ioo
  intro x hx
  dsimp only
  rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow, one_div, one_div]

private def endBound (C x : ℝ) : ℝ :=
  |C| * (1 + 2 * (1/Real.sqrt x + 1/Real.sqrt (1-x)))

private theorem endBound_integrable (C : ℝ) :
    IntegrableOn (endBound C) (Set.Ioo (0:ℝ) 1) := by
  have hr : IntegrableOn (fun x => 1 / Real.sqrt (1-x)) (Set.Ioo (0:ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      inverse_sqrt_integrable
    simpa using (hl.comp_sub_left 1).symm
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  exact (h₁.integrable.add ((inverse_sqrt_integrable.add hr).integrable.const_mul 2)).const_mul _

private theorem endBound_cell {M m : ℕ} (hp : 1 ≤ m) (hl : m < M) {x : ℝ}
    (hx : x ∈ markCell M m) (C : ℝ) :
    C * (1 + 1/Real.sqrt (min ((m:ℝ)/M) (1-(m:ℝ)/M))) ≤ endBound C x := by
  have hn : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hp
  have hxx := markCell_subset (mem_Ico.mpr ⟨hp,hl⟩) hx
  have h₀ := hxx.1
  have h₁ := sub_pos.mpr hxx.2
  have hy : 0 < (m:ℝ)/M := by positivity
  have hy' : (m:ℝ)/M < 1 := hx.1.trans_lt hxx.2
  have hxy : x ≤ 2 * ((m:ℝ)/M) := by
    rw [← mul_div_assoc]
    exact hx.2.le.trans (div_le_div_of_nonneg_right (by linarith) hn.le)
  have hleft : 1/Real.sqrt ((m:ℝ)/M) ≤ 2 * (1/Real.sqrt x) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hy.le]
    exact ⟨by positivity, by linarith⟩
  have hright : 1/Real.sqrt (1-(m:ℝ)/M) ≤ 1/Real.sqrt (1-x) :=
    div_le_div₀ zero_le_one le_rfl (by positivity) (Real.sqrt_le_sqrt (sub_le_sub_left hx.1 1))
  unfold endBound
  refine mul_le_mul (le_abs_self C) (add_le_add le_rfl ?_) (by positivity) (abs_nonneg _)
  rcases min_choice ((m:ℝ)/M) (1-(m:ℝ)/M) with he | he <;> rw [he] <;>
    linarith [show 0 ≤ 1/Real.sqrt x by positivity, show 0 ≤ 1/Real.sqrt (1-x) by positivity]

/-- The endpoint singularity in the short-arc estimate is integrable
uniformly in the mesh. The first cell contributes zero. -/
theorem mark_average_singular (hN : Tendsto N atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m < N n →
      ‖f n m‖ ≤ C * (1 + 1/Real.sqrt (min ((m:ℝ)/N n) (1-(m:ℝ)/N n))))
    (hf : ∀ x : ℝ, 0 < x → x < 1 → ∀ m : ℕ → ℕ,
      Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x) →
      Tendsto (fun n => f n (m n)) atTop (𝓝 (F x))) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), f n m) / (N n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, F x)) :=
  mark_average_of_bound hN (endBound_integrable C) (fun _ _ => by unfold endBound; positivity)
    (hb.mono fun _ hn m hm hl _ hx => (hn m hm hl).trans (endBound_cell hm hl hx C)) hf

end Pendulum.Spherical
