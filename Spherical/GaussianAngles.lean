module

public import Spherical.PhysicalAngles

/-!
# Angular integration under a Gaussian bound

The density is only controlled by a power near π. We use the Gaussian
estimate twice. Away from π it gives exponential decay against an arbitrary
integrable density. Near π it gives an integrable majorant in the rescaled
variable ξ for all powers q > −1.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

private theorem compact_decay {N : ℕ → ℕ} {l d c C : ℝ} {ρ : ℝ → ℝ} {F : ℕ → ℝ → ℂ}
    (hN : Tendsto N atTop atTop) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
    (hi : IntegrableOn ρ (Ioo l Real.pi))
    (hb : ∀ᶠ n in atTop, ∀ β ∈ Ioo l Real.pi,
      ‖F n β‖ ≤ C * Real.exp (-c*(N n*(Real.pi-β)^2))) (p a : ℝ) :
    Tendsto (fun n => (↑((N n:ℝ)^p / a) : ℂ) *
      ∫ β in Ioo l (Real.pi-d), (ρ β : ℂ) * F n β) atTop (𝓝 0) := by
  have hsub := Ioo_subset_Ioo (le_refl l) (sub_le_self Real.pi hd.le)
  let M := ∫ β in Ioo l (Real.pi-d), ‖ρ β‖
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c*d^2) (by positivity)).comp
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)).mul_const
      (C * M / |a|)
  rw [zero_mul] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with n hn
  have h := norm_integral_le_of_norm_le ((hi.mono_set hsub).integrable.norm.mul_const
      (C * Real.exp (-(c*d^2)*N n))) (f := fun β => (ρ β : ℂ) * F n β) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    rw [norm_mul,Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ((hn _ (hsub hβ)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ hd.le (show d ≤ Real.pi-β by linarith [hβ.2]) 2
    linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c*N n)])
  rw [integral_mul_const] at h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N n:ℝ)^p / |a|)).trans_eq ?_
  simp only [Function.comp_apply,M]
  ring

private def nearSample (N : ℕ) (d a q : ℝ) (ρ : ℝ → ℝ) (F : ℝ → ℂ) :=
  (Ioo 0 (d*Real.sqrt N)).indicator
    (fun ξ => (rescaledDensity ρ a q N ξ:ℂ) * F (Real.pi - ξ / Real.sqrt N))

private theorem near_substitution {N : ℕ} {d : ℝ} (hn : 0 < N) (hd : 0 < d)
    (ρ : ℝ → ℝ) (a q : ℝ) (F : ℝ → ℂ) :
    (∫ ξ in Ioi (0:ℝ), nearSample N d a q ρ F ξ) =
      (↑((N:ℝ)^((q+1)/2) / a):ℂ) *
        ∫ β in Ioo (Real.pi-d) Real.pi, (ρ β:ℂ) * F β := by
  let f := fun β => (ρ β:ℂ) * F β
  have hr : 0 < Real.sqrt N := by positivity
  have he : (∫ ξ in Ioo 0 (d*Real.sqrt N), f (Real.pi - ξ/Real.sqrt N)) =
      (Real.sqrt N:ℂ) * ∫ β in Ioo (Real.pi-d) Real.pi, f β := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_comp_sub_div f hr.ne' Real.pi,
      mul_div_cancel_right₀ d hr.ne',zero_div,sub_zero,
      intervalIntegral.integral_of_le (sub_le_self _ hd.le),integral_Ioc_eq_integral_Ioo,
      Complex.real_smul]
  rw [nearSample,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self,← scale_factor hn a q,Complex.ofReal_mul,
    mul_assoc,← he,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_
  simp only [rescaled_eq hn hξ.1,Complex.ofReal_mul,f,mul_assoc]

private theorem near_measurable {N : ℕ} {d a q : ℝ} {ρ : ℝ → ℝ} {F : ℝ → ℂ}
    (hn : 0 < N) (hd : d ≤ Real.pi) (hm : Measurable (rescaledDensity ρ a q N))
    (hf : Measurable (fun β : Ioo (0:ℝ) Real.pi => F β)) :
    Measurable (nearSample N d a q ρ F) := by
  let S := Ioo 0 (d*Real.sqrt N)
  have hr : 0 < Real.sqrt N := by positivity
  have hs (ξ : S) : Real.pi-ξ.val/Real.sqrt N ∈ Ioo 0 Real.pi :=
    ⟨sub_pos.mpr (((div_lt_iff₀ hr).mpr ξ.property.2).trans_le hd),
      sub_lt_self _ (div_pos ξ.property.1 hr)⟩
  have hfs := hf.comp (show Measurable (fun ξ : S =>
    (⟨Real.pi-ξ.val/Real.sqrt N,hs ξ⟩ : Ioo (0:ℝ) Real.pi)) by fun_prop)
  apply measurable_of_restrict_of_restrict_compl (show MeasurableSet S from measurableSet_Ioo)
  · change Measurable (fun ξ : S => nearSample N d a q ρ F ξ)
    have ho (ξ : S) : ξ.val ∈ Ioo 0 (d*Real.sqrt N) := ξ.property
    simp only [nearSample,indicator_of_mem (ho _) _]
    exact (hm.complex_ofReal.comp measurable_subtypeVal).mul hfs
  · change Measurable (fun ξ : ↥(Sᶜ) => nearSample N d a q ρ F ξ)
    have ho (ξ : ↥(Sᶜ)) : ξ.val ∉ Ioo 0 (d*Real.sqrt N) := ξ.property
    simp only [nearSample,indicator_of_notMem (ho _) _]
    exact measurable_const


/-- An exponential envelope in N(π−β)² and convergence at each positive
scaled angle imply convergence of the full angular integral. Both the
limiting integral and eventually all finite integrals are absolutely
convergent. -/
theorem gaussian_angle_limit {N : ℕ → ℕ} {l a q c C : ℝ} {ρ : ℝ → ℝ}
    {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    (hN : Tendsto N atTop atTop) (hl : 0 < l) (hr : l < Real.pi) (hq : -1 < q)
    (hc : 0 < c) (hC : 0 < C) (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo l Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hf : ∀ᶠ n in atTop, Measurable (fun β : Ioo (0:ℝ) Real.pi => F n β))
    (hb : ∀ᶠ n in atTop, ∀ β ∈ Ioo l Real.pi,
      ‖F n β‖ ≤ C * Real.exp (-c*(N n*(Real.pi-β)^2)))
    (hg : ∀ ξ : ℝ, 0 < ξ → Tendsto (fun n => F n (Real.pi-ξ/Real.sqrt (N n))) atTop (𝓝 (G ξ))) :
    (∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * F n β) (Ioo l Real.pi)) ∧
    IntegrableOn (fun ξ : ℝ => (↑(ξ^q:ℝ):ℂ) * G ξ) (Ioi (0:ℝ)) ∧
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo l Real.pi, (ρ β:ℂ) * F n β)
      atTop (𝓝 (∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * G ξ)) := by
  have hfin : ∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * F n β) (Ioo l Real.pi) := by
    filter_upwards [hf,hb] with n hfn hbn
    have hfm : AEMeasurable (F n) (volume.restrict (Ioo l Real.pi)) := by
      apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      exact hfn.comp (show Measurable (fun β : Ioo l Real.pi =>
        (⟨β.val,hl.trans β.property.1,β.property.2⟩ : Ioo (0:ℝ) Real.pi)) by fun_prop)
    refine (hi.integrable.norm.mul_const C).mono'
      ((hm.complex_ofReal.aemeasurable.mul hfm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left ((hbn _ hβ).trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))))
      (norm_nonneg _)
  obtain ⟨d,hd,hu,hcut,hp⟩ := density_near hN hr hm ht
  let Y := fun n => nearSample (N n) d a q ρ (F n)
  let B := fun ξ : ℝ => (2*C) * (ξ^q * Real.exp (-c*ξ^2))
  have hB : IntegrableOn B (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hc hq).integrable.const_mul _
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Y n) (volume.restrict (Ioi (0:ℝ))) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hp,hf] with n hn hpn hfn
    exact (near_measurable hn (by linarith [Real.pi_pos]) hpn.1 hfn).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ ξ : ℝ, 0 < ξ → ‖Y n ξ‖ ≤ B ξ := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hp,hb] with n hn hpn hbn
    intro ξ hξ
    unfold Y nearSample B
    by_cases hx : ξ ∈ Ioo 0 (d * Real.sqrt (N n))
    · have hδ := (div_lt_iff₀ (by positivity : 0 < Real.sqrt (N n))).mpr hx.2
      have hβ : Real.pi-ξ/Real.sqrt (N n) ∈ Ioo l Real.pi :=
        ⟨by linarith,sub_lt_self _ (by positivity)⟩
      have h := hbn _ hβ
      rw [sub_sub_cancel,div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)] at h
      rw [indicator_of_mem hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (hpn.2 ξ hξ hδ.le) h (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [indicator_of_notMem hx,norm_zero]
      positivity
  have hlim (ξ : ℝ) (hξ : 0 < ξ) :
      Tendsto (fun n => Y n ξ) atTop (𝓝 ((↑(ξ^q):ℂ) * G ξ)) := by
    have hs := Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    refine ((density_limit hN ht ξ hξ).ofReal.mul (hg ξ hξ)).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      (hs.const_div_atTop ξ).eventually_lt_const hd] with n hn hd'
    unfold Y nearSample
    rw [indicator_of_mem (show ξ ∈ Ioo 0 (d*Real.sqrt (N n)) from
      ⟨hξ,(div_lt_iff₀ (by positivity)).mp hd'⟩)]
  refine ⟨hfin,?_,?_⟩
  · refine hB.integrable.mono' ?_ ?_
    · obtain ⟨k,hk⟩ := eventually_atTop.mp hmeas
      have ht' : Tendsto (fun n => max n k) atTop atTop :=
        tendsto_atTop_mono (fun n => le_max_left n k) tendsto_id
      exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hk _ (le_max_right n k))
        ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ => (hlim ξ hξ).comp ht')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact le_of_tendsto (hlim ξ hξ).norm (hbound.mono fun _ h => h ξ hξ)
  · have near := tendsto_integral_filter_of_dominated_convergence B hmeas
      (hbound.mono fun _ hn => (ae_restrict_mem measurableSet_Ioi).mono hn) hB.integrable
      ((ae_restrict_mem measurableSet_Ioi).mono hlim)
    have hsum := (compact_decay hN hd hc hC hi hb ((q+1)/2) a).add near
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hfin] with n hn hfn
    unfold Y
    rw [split_angle hcut (sub_le_self _ hd.le) hfn,mul_add,near_substitution hn hd]

end Pendulum.Spherical
