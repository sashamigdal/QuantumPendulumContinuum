module

public import Spherical.ParityAverage

/-!
# The mark sum away from coalescence

For a continuous test of the separation supported inside (0,1), the
probability-normalized vorticity integral converges after summing all
marks. The limiting expression gives half weight to each parity.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Finset

theorem vorticity_compact_bound (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ N m : ℕ, k ≤ N → ∀ (β h : ℝ) (e : Point)
      (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N),
      ((m:ℝ) / N, Real.sqrt N * (Real.pi-β), h) ∈ K →
      ‖(vorticityValues N m β h e hb hs he).2‖ ≤ C := by
  choose B hB using fun b => hc.exists_bound_of_continuousOn
    (((vorticityLimits_continuous b).mono hk).snd)
  obtain ⟨k,hu⟩ := vorticity_uniform K hc hk zero_lt_one
  refine ⟨1+|B true|+|B false|,by positivity,k,?_⟩
  intro N m hN β h e hb hs he hp
  have hd := hu N m hN β h e hb hs he hp
  rw [Prod.dist_eq,max_lt_iff] at hd
  have h₁ : ‖(vorticityValues N m β h e hb hs he).2‖ ≤ 1 + B (evenMark m) := by
    have hr := dist_triangle (vorticityValues N m β h e hb hs he).2
      (vorticityLimits (evenMark m) ((m:ℝ) / N, Real.sqrt N * (Real.pi-β), h)).2 0
    rw [dist_zero_right,dist_zero_right] at hr
    exact hr.trans (add_le_add hd.2.le (hB _ _ hp))
  have h₂ : B (evenMark m) ≤ |B true|+|B false| := by
    cases evenMark m
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact h₁.trans (by linarith)

theorem vorticity_mark_average {N : ℕ → ℕ} {β h : ℕ → ℝ} {ξ h₀ a b : ℝ}
    (e : ℕ → Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
    (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop) (hξ : 0 < ξ)
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀))
    (w : C(ℝ,ℂ)) (ha : 0 < a) (hb' : b < 1) (hw : ∀ x, x ∉ Set.Icc a b → w x = 0) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), w ((m:ℝ) / N n) *
      (vorticityValues (N n) m (β n) (h n) (e n) (hb n) (h6 n) (he n)).2) / (N n:ℂ))
      atTop (𝓝 (∫ x in Set.Ioo (0:ℝ) 1,
        (w x * (vorticityLimits true (x,ξ,h₀)).2 + w x * (vorticityLimits false (x,ξ,h₀)).2)/2)) := by
  let K := Set.Icc a b ×ˢ Set.Icc (ξ/2) (ξ+1) ×ˢ Set.Icc (h₀-1) (h₀+1)
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hk : K ⊆ bulk := fun _ hp => ⟨ha.trans_le hp.1.1,hp.1.2.trans_lt hb',
    (half_pos hξ).trans_le hp.2.1.1⟩
  obtain ⟨C,hC,k,hk'⟩ := vorticity_compact_bound K hc hk
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  refine parity_average (F := fun p x => w x * (vorticityLimits p (x,ξ,h₀)).2)
    (C := |L| * C) hN he ?_ ?_ ?_
  · have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    filter_upwards [(hN'.const_div_atTop 1).eventually_lt_const ha] with n hn
    rw [Nat.cast_one, hw _ (fun ht => hn.not_ge ht.1),zero_mul]
  · filter_upwards [hN.eventually (eventually_ge_atTop k),
      hs.eventually_const_le (show ξ/2 < ξ by linarith),
      hs.eventually_le_const (show ξ < ξ+1 by linarith),
      hh.eventually_const_le (show h₀-1 < h₀ by linarith),
      hh.eventually_le_const (show h₀ < h₀+1 by linarith)] with n hn hx hy hp hq
    intro m _ _
    by_cases hm : (m:ℝ) / N n ∈ Set.Icc a b
    · rw [norm_mul]
      exact mul_le_mul ((hL _ hm).trans (le_abs_self _))
        (hk' _ _ hn _ _ _ _ _ _ ⟨hm,⟨hx,hy⟩,hp,hq⟩) (norm_nonneg _) (abs_nonneg _)
    · rw [hw _ hm,zero_mul,norm_zero]
      positivity
  · intro x hx hy p m hp hm
    exact ((w.continuous.tendsto x).comp hm).mul
      (vorticity_limit e hb h6 he hN hp hx hy hξ hm hs hh).2

end Pendulum.Spherical
