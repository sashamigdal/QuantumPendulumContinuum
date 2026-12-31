module

public import Spherical.PhysicalAngles

/-!
# Integrating a compact range of scaled angles

On 0 < l ≤ ξ ≤ u the density near π is controlled by its asymptotic.
An ordinary locally uniform bound suffices here. This lemma makes no
assertion about either tail in ξ.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Set

theorem window_substitution {N : ℕ} (hN : 0 < N) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (ρ : ℝ → ℝ) (a q : ℝ) (F : ℝ → ℂ) :
    (∫ ξ in Ioo l u, (rescaledDensity ρ a q N ξ:ℂ) * F (Real.pi - ξ / Real.sqrt N)) =
      (↑((N:ℝ)^((q+1)/2) / a):ℂ) *
        ∫ β in Ioo (Real.pi-u/Real.sqrt N) (Real.pi-l/Real.sqrt N), (ρ β:ℂ) * F β := by
  let f := fun β => (ρ β:ℂ) * F β
  have hr : 0 < Real.sqrt N := by positivity
  have he : (∫ ξ in Ioo l u, f (Real.pi - ξ/Real.sqrt N)) =
      (Real.sqrt N:ℂ) * ∫ β in Ioo (Real.pi-u/Real.sqrt N) (Real.pi-l/Real.sqrt N), f β := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_comp_sub_div f hr.ne' Real.pi,
      intervalIntegral.integral_of_le (sub_le_sub_left (div_le_div_of_nonneg_right hu hr.le) _),
      integral_Ioc_eq_integral_Ioo, Complex.real_smul]
  rw [← scale_factor hN a q, Complex.ofReal_mul, mul_assoc, ← he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_
  simp only [rescaled_eq hN (hl.trans hξ.1), Complex.ofReal_mul,f,mul_assoc]

theorem angular_window_limit {N : ℕ → ℕ} {l u a q : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (hl : 0 < l) (hu : l ≤ u) (hm : Measurable ρ)
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {C : ℝ}
    (hf : ∀ᶠ n in atTop, Measurable (fun β : Ioo (0:ℝ) Real.pi => F n β))
    (hb : ∀ᶠ n in atTop, ∀ ξ ∈ Icc l u, ‖F n (Real.pi-ξ/Real.sqrt (N n))‖ ≤ C)
    (hg : ∀ ξ ∈ Ioo l u, Tendsto (fun n => F n (Real.pi-ξ/Real.sqrt (N n))) atTop (𝓝 (G ξ))) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo (Real.pi-u/Real.sqrt (N n)) (Real.pi-l/Real.sqrt (N n)), (ρ β:ℂ) * F n β)
      atTop (𝓝 (∫ ξ in Ioo l u, (↑(ξ^q):ℂ) * G ξ)) := by
  obtain ⟨d,hd,hu',_,hp⟩ := density_near hN Real.pi_pos hm ht
  have hS := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)
  have hs : ∀ᶠ n in atTop, ∀ ξ ∈ Ioo l u,
      0 < ξ/Real.sqrt (N n) ∧ ξ/Real.sqrt (N n) ≤ d := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      (hS.const_div_atTop u).eventually_le_const hd] with n hn hs
    intro ξ hξ
    exact ⟨div_pos (hl.trans hξ.1) (by positivity),
      (div_le_div_of_nonneg_right hξ.2.le (by positivity)).trans hs⟩
  let B := fun ξ : ℝ => 2*ξ^q*C
  have hi : IntegrableOn B (Ioo l u) := by
    have hB : ContinuousOn B (Icc l u) := by
      unfold B
      have hp : ContinuousOn (fun ξ : ℝ => ξ^q) (Icc l u) := by
        exact (continuousOn_id (s := Icc l u)).rpow_const (fun _ hx => Or.inl (hl.trans_le hx.1).ne')
      exact (continuousOn_const.mul hp).mul continuousOn_const
    exact (hB.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  suffices H : Tendsto (fun n => ∫ ξ in Ioo l u, (rescaledDensity ρ a q (N n) ξ:ℂ) *
        F n (Real.pi-ξ/Real.sqrt (N n))) atTop (𝓝 (∫ ξ in Ioo l u, (↑(ξ^q):ℂ) * G ξ)) by
    refine H.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact window_substitution hn hl hu ρ a q (F n)
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi.integrable ?_
  · filter_upwards [hp,hf,hs] with n hpn hfn hsn
    have hξ (ξ : Ioo l u) : Real.pi-ξ.val/Real.sqrt (N n) ∈ Ioo (0:ℝ) Real.pi := by
      obtain ⟨h₁,h₂⟩ := hsn ξ ξ.property
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hfm : AEMeasurable (fun ξ => F n (Real.pi-ξ/Real.sqrt (N n))) (volume.restrict (Ioo l u)) := by
      apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      exact hfn.comp (show Measurable (fun ξ : Ioo l u =>
        (⟨Real.pi-ξ.val/Real.sqrt (N n),hξ ξ⟩ : Ioo (0:ℝ) Real.pi)) by fun_prop)
    exact (hpn.1.complex_ofReal.aemeasurable.mul hfm).aestronglyMeasurable
  · filter_upwards [hp,hb,hs] with n hpn hbn hsn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hpn.2 ξ (hl.trans hξ.1) (hsn ξ hξ).2)
      (hbn ξ (Ioo_subset_Icc_self hξ)) (norm_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (hl.trans hξ.1).le _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    exact (density_limit hN ht ξ (hl.trans hξ.1)).ofReal.mul (hg ξ hξ)

end Pendulum.Spherical
