module

public import Spherical.PhysicalAngles
public import Spherical.SmallAngles

/-!
# Removing the positive angular cutoff in the bulk integral

The small-angle Gaussian gives a second integrable majorant, this
time with ξ = √N β. A density of smaller order at zero than at π
therefore gives no contribution from the zero-angle endpoint.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

theorem physicalBulk_small {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} {β : ℝ}, 48 ≤ N → Even N → 0 < β → β ≤ Real.pi/4 →
      ‖physicalBulk N h β‖ ≤ envelopeConstant * Real.exp (-c*(N*β^2)) := by
  obtain ⟨c,hc,hg⟩ := small_angle_ratio (abs_pos.mpr hh)
  refine ⟨c,hc,?_⟩
  intro N β hN he hd hu
  have hn : 0 < N := by omega
  have hC := envelopeConstant_pos
  rw [physicalBulk, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (envelopeConstant * Real.exp (-c*(N*β^2))) ?_).trans ?_
  · intro m hm
    obtain ⟨hm,hm'⟩ := Finset.mem_Ico.mp hm
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hg hN he hm hm' hd hu le_rfl)
  · rw [nsmul_eq_mul, Nat.card_Ico, mul_comm]
    gcongr
    exact Nat.sub_le _ _

private def zeroSample (N : ℕ) (h d ξ : ℝ) : ℂ :=
  if 0 < ξ / Real.sqrt N ∧ ξ / Real.sqrt N ≤ d then physicalBulk N h (ξ / Real.sqrt N)
  else 0

private theorem on_small_angle {S : Set ℝ} (F : ℝ → ℂ)
    (hF : Measurable (fun b : Ioo (0:ℝ) Real.pi => F b))
    {β : S → ℝ} (hβ : Measurable β) (hb : ∀ ξ, β ξ ∈ Ioo 0 Real.pi) :
    Measurable (fun ξ => F (β ξ)) :=
  hF.comp (hβ.subtype_mk (h := hb))

private theorem zeroSample_measurable {N : ℕ} (hs : 6 ≤ N) {d : ℝ} (hd : d ≤ Real.pi/4)
    (h : ℝ) : Measurable (zeroSample N h d) := by
  let β := fun ξ : ℝ => ξ / Real.sqrt N
  let S := {ξ : ℝ | 0 < β ξ ∧ β ξ ≤ d}
  have hβ : Measurable β := measurable_id.div_const _
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hβ).inter (measurableSet_le hβ measurable_const)
  have hb (ξ : S) : β ξ ∈ Ioo 0 Real.pi := by
    obtain ⟨h₁,h₂⟩ := ξ.property
    exact ⟨h₁,by linarith⟩
  apply measurable_of_restrict_of_restrict_compl hS
  · have H (ξ : S) : 0 < (ξ:ℝ) / Real.sqrt N ∧ (ξ:ℝ) / Real.sqrt N ≤ d := ξ.property
    change Measurable (fun ξ : S => zeroSample N h d ξ)
    simp only [zeroSample, H, physicalBulk]
    refine Measurable.div_const (Finset.measurable_fun_sum _ ?_) _
    intro m hm
    obtain ⟨hm,hn⟩ := Finset.mem_Ico.mp hm
    have hm' (u : ℝ) : Measurable (fun ξ : S => midpointWalk N m (β ξ) u) :=
      on_small_angle (fun b => midpointWalk N m b u) (midpointWalk_measurable hs hm hn u)
        (hβ.comp measurable_subtypeVal) hb
    exact (hm' h).div (hm' 0)
  · have H (ξ : ↥(Sᶜ)) : ¬ (0 < (ξ:ℝ) / Real.sqrt N ∧ (ξ:ℝ) / Real.sqrt N ≤ d) := ξ.property
    change Measurable (fun ξ : ↥(Sᶜ) => zeroSample N h d ξ)
    simp only [zeroSample, H, ite_false]
    exact measurable_const

private def zeroDensity (ρ : ℝ → ℝ) (q : ℝ) (N : ℕ) (ξ : ℝ) : ℝ :=
  ξ^q * (ρ (ξ / Real.sqrt N) / (ξ / Real.sqrt N)^q)

private theorem zero_substitution {N : ℕ} (hn : 0 < N) {d : ℝ} (hd : 0 < d)
    (h q : ℝ) (ρ : ℝ → ℝ) :
    (∫ ξ in Ioi (0:ℝ), (zeroDensity ρ q N ξ : ℂ) * zeroSample N h d ξ) =
      (↑((N:ℝ)^((q+1)/2)) : ℂ) * ∫ β in Ioo 0 d, (ρ β : ℂ) * physicalBulk N h β := by
  let r := Real.sqrt N
  have hr : 0 < r := by unfold r; positivity
  let f := fun β => (ρ β : ℂ) * physicalBulk N h β
  have he (ξ : ℝ) : (0 < ξ/r ∧ ξ/r ≤ d) ↔ ξ ∈ Ioc 0 (d*r) := by
    rw [mem_Ioc, div_le_iff₀ hr, lt_div_iff₀ hr, zero_mul]
  have hw : r^q * r = (N:ℝ)^((q+1)/2) := by
    rw [← Real.rpow_add_one hr.ne']
    unfold r
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ N)]
    ring_nf
  have hi : (∫ ξ in Ioi (0:ℝ), (Ioc 0 (d*r)).indicator (fun x => f (x/r)) ξ) =
      (r:ℂ) * ∫ β in Ioo 0 d, f β := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ d*r),
      intervalIntegral.integral_comp_div f hr.ne', mul_div_cancel_right₀ d hr.ne', zero_div,
      intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo, Complex.real_smul]
  rw [← hw, Complex.ofReal_mul, mul_assoc, ← hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ hξ
  have hz : 0 < ξ := hξ
  have hρ : zeroDensity ρ q N ξ = r^q * ρ (ξ/r) := by
    change ξ^q * (ρ (ξ/r) / (ξ/r)^q) = _
    rw [Real.div_rpow hz.le hr.le]
    have := Real.rpow_pos_of_pos hz q
    have := Real.rpow_pos_of_pos hr q
    field_simp
  dsimp only
  rw [hρ, Complex.ofReal_mul]
  unfold zeroSample
  simp only [r] at he
  simp only [he, indicator]
  split <;> simp [f,r,mul_assoc]

theorem physical_bulk_limit_with_zero {N : ℕ → ℕ} {a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β / β^q| ≤ B)
    (hz : ∀ ξ : ℝ, 0 < ξ → Tendsto (fun n =>
      (↑(ρ (ξ/Real.sqrt (N n)) / (ξ/Real.sqrt (N n))^q) : ℂ) *
        physicalBulk (N n) h (ξ/Real.sqrt (N n))) atTop (𝓝 0)) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a) : ℂ) *
      ∫ β in Ioo 0 Real.pi, (ρ β : ℂ) * physicalBulk (N n) h β)
      atTop (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  obtain ⟨u,hu,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  change 0 < u at hu
  let d := min u (Real.pi/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ Real.pi/4 := min_le_right _ _
  have hl : d < Real.pi := by linarith
  obtain ⟨c,hc,hg⟩ := physicalBulk_small hh
  let G := fun ξ : ℝ => B * envelopeConstant * (ξ^q * Real.exp (-c*ξ^2))
  have hG : IntegrableOn G (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hc hq).integrable.const_mul _
  have hC := envelopeConstant_pos
  have h₁ : Tendsto (fun n => ∫ ξ in Ioi (0:ℝ),
        (zeroDensity ρ q (N n) ξ : ℂ) * zeroSample (N n) h d ξ) atTop (𝓝 0) := by
    rw [← show (∫ _ξ in Ioi (0:ℝ), (0:ℂ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG.integrable ?_
    · filter_upwards [hN.eventually (eventually_ge_atTop 6)] with n hn
      have hp : Measurable (zeroDensity ρ q (N n)) := by unfold zeroDensity; fun_prop
      exact (hp.complex_ofReal.mul (zeroSample_measurable hn hd' h)).aestronglyMeasurable
    · filter_upwards [hN.eventually (eventually_ge_atTop 48),he] with n hn hev
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      change 0 < ξ at hξ
      have hn' : 0 < N n := by omega
      unfold zeroSample G
      split
      next hξ' =>
        have hr : |ρ (ξ/Real.sqrt (N n)) / (ξ/Real.sqrt (N n))^q| ≤ B :=
          hb' ⟨hξ'.1,hξ'.2.trans (min_le_left _ _)⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zeroDensity, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hξ _)]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity))
          (hg hn hev hξ'.1 (hξ'.2.trans hd')) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : (N n:ℝ) ≠ 0),
          neg_mul]
        ring
      · rw [mul_zero,norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      change 0 < ξ at hξ
      have hlim : Tendsto (fun n => ξ / Real.sqrt (N n)) atTop (𝓝 0) :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hN :
          Tendsto (fun n => (N n:ℝ)) atTop atTop)).const_div_atTop ξ
      have hz' := (hz ξ hξ).const_mul (↑(ξ^q) : ℂ)
      rw [mul_zero] at hz'
      refine hz'.congr' ?_
      filter_upwards [hlim.eventually_le_const hd, hN.eventually (eventually_gt_atTop 0)] with n hn hp
      rw [zeroDensity,zeroSample,ite_eq_left ⟨by positivity,hn⟩,Complex.ofReal_mul,mul_assoc]
  have h₂ := physical_bulk_limit hN he hd hl ha hq hh hm
    (hi.mono_set (Ioo_subset_Ioo hd.le le_rfl)) ht
  have hh' := (h₁.div_const (a:ℂ)).add h₂
  rw [zero_div,zero_add] at hh'
  refine hh'.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
  rw [split_angle hd.le hl.le (physicalBulk_integrable hn hev le_rfl le_rfl h hi), mul_add,
    zero_substitution (by omega) hd, Complex.ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- An endpoint density of order o(β^q) at zero suffices. -/
theorem physical_bulk_limit_zero {N : ℕ → ℕ} {a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hz : Tendsto (fun β : ℝ => ρ β / β^q) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a) : ℂ) *
      ∫ β in Ioo 0 Real.pi, (ρ β : ℂ) * physicalBulk (N n) h β)
      atTop (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  refine physical_bulk_limit_with_zero hN he ha hq hh hm hi ht zero_lt_one
    (hz.abs.eventually_le_const (by simp)) ?_
  intro ξ hξ
  have hs : Tendsto (fun n => Real.sqrt (N n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hN)
  have hd : Tendsto (fun n => ξ / Real.sqrt (N n)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.const_div_atTop ξ, ?_⟩
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_pos hξ hn
  obtain ⟨c,_,hg⟩ := physicalBulk_small hh
  have h := (hz.comp hd).abs.mul_const (envelopeConstant * Real.exp (-c*ξ^2))
  rw [abs_zero,zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hN.eventually (eventually_ge_atTop 48),he,
    hd.eventually (Ioc_mem_nhdsGT (by positivity : (0:ℝ) < Real.pi/4))] with n hn hev hβ
  have hn' : 0 < N n := by omega
  have he' := hg hn hev hβ.1 hβ.2
  rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : (N n:ℝ) ≠ 0)] at he'
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)

end Pendulum.Spherical
