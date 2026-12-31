module

public import Spherical.FullAngles
public import Spherical.FastPhaseGap

/-!
# Equal endpoint powers in the integrated denominator

For each fixed ξ > 0, the fields at β = ξ/√N diverge. A fixed
harmonic cutoff L therefore gives damping at rate L² ξ² eventually,
and L can be arbitrarily large. Together with the uniform Gaussian,
this covers the whole angle range when the density is O(β^q) at
zero, in particular the case of a bounded density and q = 0.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

private theorem coupling_diverges {N m : ℕ} {β h B : ℝ} (hm : 0 < m) (hn : m ≤ N)
    (hB : 0 < B) (hd : 0 < β) (hu : β ≤ Real.pi/4) (hh : B*β ≤ |h|) :
    B ≤ |coupling N m β h| := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < β/2 by positivity) (by linarith)
  rw [coupling,abs_div,abs_mul,Nat.abs_cast,abs_of_pos (by positivity :
    0 < 2 * Real.sin (β/2) * (m:ℝ)),le_div_iff₀ (by positivity)]
  have he : 2 * Real.sin (β/2) ≤ β := by linarith [Real.sin_le (by positivity : 0 ≤ β/2)]
  rw [← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left he hB.le).trans hh)
    (Nat.cast_le.mpr hn) (by positivity) (abs_nonneg _)

theorem fast_angle_ratio {h : ℝ} (hh : h ≠ 0) (L : ℕ) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ {N m : ℕ} {β : ℝ}, 48 ≤ N → Even N → 0 < m → m < N →
      0 < β → β ≤ d →
      ‖midpointWalk N m β h / midpointWalk N m β 0‖ +
      ‖vertexWalk N m β h / vertexWalk N m β 0‖ ≤
        envelopeConstant * Real.exp (-(gap * (L:ℝ)^2 / 64 / 8)*(N*β^2)) := by
  obtain ⟨B,hB,hg⟩ := fast_phase_gap L
  have hp := gap_pos
  refine ⟨min (Real.pi/4) (min (1/L) (|h|/B)),by positivity,?_⟩
  intro N m β hN he hm hn hd hu
  obtain ⟨hu,hu'⟩ := le_min_iff.mp hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu'
  rw [le_div_iff₀ (by positivity),mul_comm] at h₁ h₂
  refine small_ratio_from_arcs hN he hm hn hd hu (coupling_diverges hm hn.le hB hd hu h₂)
    (coupling_diverges (by omega) (Nat.sub_le _ _) hB hd hu (by rwa [abs_neg])) ?_
  intro b j X Y hb hj hx hy
  have hh' := hg hd hu h₁ hb
  rw [mul_div_right_comm] at hh'
  exact small_arc_decay_from_gap hd hu (by positivity) hh' hN hj hx hy

/-- The zero-angle contribution vanishes even on the Gaussian scale,
because the physical field includes the divergent radius. -/
theorem physicalBulk_zero_limit {N : ℕ → ℕ} {h ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hh : h ≠ 0) (hξ : 0 < ξ) :
    Tendsto (fun n => physicalBulk (N n) h (ξ/Real.sqrt (N n))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := gap_pos
  have hh' : Tendsto (fun L : ℕ => -(gap * (L:ℝ)^2 / 64 / 8)*ξ^2) atTop atBot := by
    have hh₀ : Tendsto (fun L : ℕ => (L:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    refine (hh₀.const_mul_atTop_of_neg
      (show -(gap/64/8)*ξ^2 < 0 by rw [neg_mul]; exact neg_neg_of_pos (by positivity))).congr' ?_
    exact .of_forall fun L => by ring
  have hlim := (Real.tendsto_exp_atBot.comp hh').const_mul envelopeConstant
  rw [mul_zero] at hlim
  obtain ⟨L,hL,hε'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hε)).exists
  obtain ⟨d,hd,hg⟩ := fast_angle_ratio hh L hL
  have hβ : Tendsto (fun n => ξ/Real.sqrt (N n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hN :
      Tendsto (fun n => (N n:ℝ)) atTop atTop)).const_div_atTop ξ
  filter_upwards [hN.eventually (eventually_ge_atTop 48), he, hβ.eventually_le_const hd]
    with n hn hev hu
  have hn' : 0 < N n := by omega
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hε'
  simp only [Function.comp_apply]
  rw [physicalBulk,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (envelopeConstant * Real.exp (-(gap * (L:ℝ)^2 / 64 / 8)*ξ^2)) ?_).trans ?_
  · intro m hm
    obtain ⟨hm,hm'⟩ := Finset.mem_Ico.mp hm
    have h := hg hn hev hm hm' (by positivity) hu
    rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : (N n:ℝ) ≠ 0)] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  · have := envelopeConstant_pos
    rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
    gcongr
    exact Nat.sub_le _ _

/-- No positive angular cutoff is required for the bulk denominator
when the weight at zero is of order β^q or smaller. -/
theorem physical_bulk_limit_no_cutoff {N : ℕ → ℕ} {a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β| ≤ B * β^q) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a) : ℂ) *
      ∫ β in Ioo 0 Real.pi, (ρ β : ℂ) * physicalBulk (N n) h β)
      atTop (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  have hb' : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β / β^q| ≤ B := by
    filter_upwards [self_mem_nhdsWithin,hb] with β hβ h
    have hp := Real.rpow_pos_of_pos (show 0 < β from hβ) q
    rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine physical_bulk_limit_with_zero hN he ha hq hh hm hi ht hB hb' ?_
  intro ξ hξ
  have hs : Tendsto (fun n => Real.sqrt (N n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hN)
  have hd : Tendsto (fun n => ξ / Real.sqrt (N n)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.const_div_atTop ξ, ?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_pos hξ hn
  have hz := (physicalBulk_zero_limit hN he hh hξ).norm.const_mul B
  rw [norm_zero,mul_zero] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hd.eventually hb'] with n hn
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- The same formula for endpoint powers p ≥ q. This includes all
p > q as well as a bounded density with a nonzero value at π (q = 0). -/
theorem physical_bulk_power_no_cutoff {N : ℕ → ℕ} {a p q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hp : q ≤ p) {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β| ≤ B * β^p) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a) : ℂ) *
      ∫ β in Ioo 0 Real.pi, (ρ β : ℂ) * physicalBulk (N n) h β)
      atTop (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  refine physical_bulk_limit_no_cutoff hN he ha hq hh hm hi ht hB ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),hb] with β hβ h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hβ.1 hβ.2 hp) hB.le)

end Pendulum.Spherical
