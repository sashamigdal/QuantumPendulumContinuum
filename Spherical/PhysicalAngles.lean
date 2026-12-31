module

public import Spherical.AngleSubstitution
public import Spherical.FixedAngles

/-!
# The integrated bulk denominator at positive angular cutoff

For a density ρ(π−δ) asymptotic to a δ^q the scaling factor in §S38
selects the region δ of order N^(-1/2). The complementary compact interval
is exponentially suppressed in N. The denominator at each angle uses
the finite return mass. Normalization of the angular density is unnecessary.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

private theorem bulk_compact_bound {h : ℝ} (hh : h ≠ 0) {l r : ℝ} (hl : 0 < l)
    (hr : r < Real.pi) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ}, 72 ≤ N → Even N →
      ∀ β ∈ Ioo l r, ‖physicalBulk N h β‖ ≤ C * Real.exp (-c*N) := by
  have hi : Icc l r ⊆ Ioo 0 Real.pi := fun _ hβ =>
    ⟨hl.trans_le hβ.1, hβ.2.trans_lt hr⟩
  obtain ⟨C,c,hC,hc,hg⟩ := fixed_angle_ratio isCompact_Icc hi (abs_pos.mpr hh)
  refine ⟨C,c,hC,hc,?_⟩
  intro N hN he β hβ
  have hn : 0 < N := by omega
  rw [physicalBulk, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (C * Real.exp (-c*N)) ?_).trans ?_
  · intro m hm
    obtain ⟨hm,hm'⟩ := Finset.mem_Ico.mp hm
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hg (Ioo_subset_Icc_self hβ) le_rfl hN he hm hm')
  · rw [nsmul_eq_mul, Nat.card_Ico, mul_comm]
    gcongr
    exact Nat.sub_le _ _

/-- The contribution of any compact interval inside the physical angle
range vanishes after multiplication by any fixed power of N. -/
theorem physicalBulk_compact {N : ℕ → ℕ} {h l r : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hh : h ≠ 0) (hl : 0 < l) (hr : r < Real.pi) (hi : IntegrableOn ρ (Ioo l r))
    (p a : ℝ) :
    Tendsto (fun n => (↑((N n:ℝ)^p / a) : ℂ) *
      ∫ β in Ioo l r, (ρ β : ℂ) * physicalBulk (N n) h β) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,hg⟩ := bulk_compact_bound hh hl hr
  let M := ∫ β in Ioo l r, ‖ρ β‖
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)).mul_const
      (C * M / |a|)
  rw [zero_mul] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hN.eventually (eventually_ge_atTop 72),he] with n hn hev
  have hh' := norm_integral_le_of_norm_le (hi.integrable.norm.mul_const (C * Real.exp (-c*N n)))
    (f := fun β => (ρ β : ℂ) * physicalBulk (N n) h β) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hg hn hev β hβ) (norm_nonneg _))
  rw [integral_mul_const] at hh'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (N n:ℝ)^p / |a|)).trans_eq ?_
  simp only [Function.comp_apply, M]
  ring

theorem density_near {N : ℕ → ℕ} {l a q : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (hl : l < Real.pi) (hm : Measurable ρ)
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ Real.pi/4 ∧ l ≤ Real.pi-d ∧
      ∀ᶠ n in atTop, Measurable (rescaledDensity ρ a q (N n)) ∧
        ∀ ξ : ℝ, 0 < ξ → ξ / Real.sqrt (N n) ≤ d →
          |rescaledDensity ρ a q (N n) ξ| ≤ 2 * ξ^q := by
  obtain ⟨u,hu,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.abs.eventually_le_const (by norm_num : |(1:ℝ)| < 2))
  change 0 < u at hu
  let d := min u (min (Real.pi/4) (Real.pi-l))
  have hp := sub_pos.mpr hl
  refine ⟨d,by unfold d; positivity,(min_le_right _ _).trans (min_le_left _ _),
    by have : d ≤ Real.pi-l := (min_le_right _ _).trans (min_le_right _ _); linarith,?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  refine ⟨by unfold rescaledDensity; fun_prop, fun ξ hξ hξ' => ?_⟩
  have hδ : ξ / Real.sqrt (N n) ∈ Ioc 0 u := ⟨by positivity, hξ'.trans (min_le_left _ _)⟩
  unfold rescaledDensity
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb hδ) (Real.rpow_pos_of_pos hξ q).le

theorem density_limit {N : ℕ → ℕ} {a q : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (ξ : ℝ) (hξ : 0 < ξ) :
    Tendsto (fun n => rescaledDensity ρ a q (N n) ξ) atTop (𝓝 (ξ^q)) := by
  have hs : Tendsto (fun n => Real.sqrt (N n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hN)
  have hd : Tendsto (fun n => ξ / Real.sqrt (N n)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.const_div_atTop ξ, ?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_pos hξ hn
  simpa only [mul_one, Function.comp_apply, rescaledDensity] using (ht.comp hd).const_mul (ξ^q)

theorem split_angle {l b r : ℝ} (hl : l ≤ b) (hr : b ≤ r) {f : ℝ → ℂ}
    (hi : IntegrableOn f (Ioo l r)) :
    (∫ β in Ioo l r, f β) = (∫ β in Ioo l b, f β) + ∫ β in Ioo b r, f β := by
  have ht {x y : ℝ} (hx : l ≤ x) (hy : y ≤ r) (hxy : x ≤ y) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hi.mono_set (Ioo_subset_Ioo hx hy)))
  have h := intervalIntegral.integral_add_adjacent_intervals (ht le_rfl hr hl) (ht hl le_rfl hr)
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (hl.trans hr)] at h
  simpa only [integral_Ioc_eq_integral_Ioo] using h.symm

/-- The D* component of the integrated even walk at nonzero separation
for β* > 0 and all exponents q > −1. The density hypothesis is the
right-hand asymptotic ρ(π−δ)/(a δ^q) → 1. -/
theorem physical_bulk_limit {N : ℕ → ℕ} {β₀ a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 < β₀) (hr : β₀ < Real.pi) (_ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo β₀ Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a) : ℂ) *
      ∫ β in Ioo β₀ Real.pi, (ρ β : ℂ) * physicalBulk (N n) h β)
      atTop (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  obtain ⟨d,hd,hu,hb,hp⟩ := density_near hN hr hm ht
  have hs : Real.pi-d < Real.pi := sub_lt_self _ hd
  have ht₁ := physicalBulk_compact hN he hh hl hs
    (hi.mono_set (Ioo_subset_Ioo le_rfl hs.le)) ((q+1)/2) a
  have hi' (c : ℝ) (hc : 0 < c) :
      IntegrableOn (fun ξ => 2 * ξ^q * Real.exp (-c*ξ^2)) (Ioi 0) := by
    simpa only [mul_assoc, IntegrableOn] using (integrableOn_rpow_mul_exp_neg_mul_sq hc hq).integrable.const_mul 2
  have ht₂ := bulk_integral_limit true (B := fun ξ => 2 * ξ^q) hN he hd hu hh hp hi'
    (density_limit hN ht)
  have ht' := ht₁.add ht₂
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
  rw [split_angle hb hs.le (physicalBulk_integrable hn hev hl.le le_rfl h hi), mul_add,
    physicalBulk_substitution hn hev hd (by linarith) h (hi.mono_set (Ioo_subset_Ioo hb le_rfl))]

end Pendulum.Spherical
