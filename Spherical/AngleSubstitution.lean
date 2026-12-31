module

public import Spherical.BulkIntegral

/-!
# The physical turning angle and the scaled angular coordinate

Here ρ is a density in β and the cutoff in the slow step is d. Substituting
β = π − ξ/√N in the near-endpoint integral supplies the Jacobian 1/√N.
The scaled density is written as a power times the asymptotic ratio, so
the bound needed for dominated convergence holds throughout the cutoff.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

/-- The finite denominator D* with each term normalized by the
return mass at its own physical angle. -/
def physicalBulk (N : ℕ) (h β : ℝ) : ℂ :=
  (∑ m ∈ Finset.Ico 1 N, midpointWalk N m β h / midpointWalk N m β 0) / (N:ℂ)

def rescaledDensity (ρ : ℝ → ℝ) (a q : ℝ) (N : ℕ) (ξ : ℝ) : ℝ :=
  ξ^q * (ρ (Real.pi - ξ / Real.sqrt N) / (a * (ξ / Real.sqrt N)^q))

theorem rescaled_eq {N : ℕ} (hN : 0 < N) {ξ : ℝ} (hξ : 0 < ξ)
    (ρ : ℝ → ℝ) (a q : ℝ) :
    rescaledDensity ρ a q N ξ = (Real.sqrt N ^ q / a) * ρ (Real.pi - ξ / Real.sqrt N) := by
  rw [rescaledDensity, Real.div_rpow hξ.le (Real.sqrt_nonneg _) q]
  have hx := Real.rpow_pos_of_pos hξ q
  have hs := Real.rpow_pos_of_pos (show 0 < Real.sqrt N by positivity) q
  by_cases ha : a = 0
  · simp [ha]
  field_simp

theorem scale_factor {N : ℕ} (hN : 0 < N) (a q : ℝ) :
    (Real.sqrt N ^ q / a) * Real.sqrt N = (N:ℝ)^((q+1)/2) / a := by
  rw [div_mul_eq_mul_div, ← Real.rpow_add_one (by positivity : Real.sqrt N ≠ 0),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ N)]
  ring_nf

private theorem cut_substitution (f : ℝ → ℂ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (∫ ξ in Ioi (0:ℝ), if 0 < ξ/r ∧ ξ/r ≤ d then f (Real.pi-ξ/r) else (0:ℂ)) =
      (r:ℂ) * ∫ β in Ioo (Real.pi-d) Real.pi, f β := by
  have he (ξ : ℝ) : (0 < ξ/r ∧ ξ/r ≤ d) ↔ ξ ∈ Ioc 0 (d*r) := by
    rw [mem_Ioc, div_le_iff₀ hr, lt_div_iff₀ hr, zero_mul]
  simp_rw [he]
  have hi (ξ : ℝ) : (if ξ ∈ Ioc 0 (d*r) then f (Real.pi-ξ/r) else (0:ℂ)) =
      (Ioc 0 (d*r)).indicator (fun x => f (Real.pi-x/r)) ξ := by
    by_cases h : ξ ∈ Ioc 0 (d*r) <;> simp [h]
  simp_rw [hi]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ d*r),
    intervalIntegral.integral_comp_sub_div f hr.ne' Real.pi, mul_div_cancel_right₀ d hr.ne',
    zero_div, sub_zero, intervalIntegral.integral_of_le (by linarith : Real.pi-d ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo, Complex.real_smul]

theorem bulkSample_substitution {N : ℕ} (hN : 0 < N) (m : ℕ) {d : ℝ} (hd : 0 < d)
    (h : ℝ) (ρ : ℝ → ℝ) (a q : ℝ) :
    (∫ ξ in Ioi (0:ℝ), (rescaledDensity ρ a q N ξ : ℂ) * bulkSample true N m d h ξ) =
      (↑((N:ℝ)^((q+1)/2) / a) : ℂ) *
        ∫ β in Ioo (Real.pi-d) Real.pi,
          (ρ β : ℂ) * (midpointWalk N m β h / midpointWalk N m β 0) := by
  let f := fun β => (ρ β : ℂ) * (midpointWalk N m β h / midpointWalk N m β 0)
  have he := cut_substitution f (by positivity : 0 < Real.sqrt N) hd
  rw [← scale_factor hN a q, Complex.ofReal_mul, mul_assoc, ← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ hξ
  simp only [rescaled_eq hN hξ, Complex.ofReal_mul, bulkSample, ite_true, f]
  split <;> simp [mul_assoc]

private theorem ratio_integrable {N m : ℕ} (hN : 6 ≤ N) (he : Even N)
    (hm : 0 < m) (hn : m < N) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ Real.pi)
    (h : ℝ) {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Ioo l r)) :
    IntegrableOn (fun β => (ρ β : ℂ) * (midpointWalk N m β h / midpointWalk N m β 0))
      (Ioo l r) := by
  have hs := Ioo_subset_Ioo hl hr
  have hm' (u : ℝ) : AEMeasurable (fun β => midpointWalk N m β u) (volume.restrict (Ioo l r)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
    let g : Ioo l r → Ioo (0:ℝ) Real.pi := fun β => ⟨β,hs β.property⟩
    have hg : Measurable g := measurable_subtypeVal.subtype_mk
    simpa only [Function.comp_def,g] using (midpointWalk_measurable hN hm hn u).comp hg
  refine hi.integrable.norm.mono' ?_ ?_
  · exact (hi.integrable.aemeasurable.complex_ofReal.mul ((hm' h).div (hm' 0))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (midpointWalk_ratio_bound N m β h (hs hβ) hN he hm hn)

private theorem density_mul (N : ℕ) (h : ℝ) (ρ : ℝ → ℝ) (β : ℝ) :
    (ρ β : ℂ) * physicalBulk N h β =
      (∑ m ∈ Finset.Ico 1 N, (ρ β : ℂ) * (midpointWalk N m β h / midpointWalk N m β 0)) /
        (N:ℂ) := by
  rw [physicalBulk, ← mul_div_assoc, Finset.mul_sum]

theorem physicalBulk_integrable {N : ℕ} (hN : 6 ≤ N) (he : Even N)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ Real.pi) (h : ℝ) {ρ : ℝ → ℝ}
    (hi : IntegrableOn ρ (Ioo l r)) :
    IntegrableOn (fun β => (ρ β : ℂ) * physicalBulk N h β) (Ioo l r) := by
  simp only [density_mul]
  exact (integrable_finsetSum _ (fun m hm => ratio_integrable hN he (Finset.mem_Ico.mp hm).1
    (Finset.mem_Ico.mp hm).2 hl hr h hi)).div_const _

theorem physicalBulk_substitution {N : ℕ} (hN : 6 ≤ N) (he : Even N)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ Real.pi) (h : ℝ) {ρ : ℝ → ℝ}
    (hi : IntegrableOn ρ (Ioo (Real.pi-d) Real.pi)) (a q : ℝ) :
    integratedBulk true N d h (rescaledDensity ρ a q N) =
      (↑((N:ℝ)^((q+1)/2) / a) : ℂ) *
        ∫ β in Ioo (Real.pi-d) Real.pi, (ρ β : ℂ) * physicalBulk N h β := by
  simp only [integratedBulk, bulkSample_substitution (by omega : 0 < N) _ hd, density_mul, integral_div]
  rw [integral_finsetSum _ (fun m hm => ratio_integrable hN he (Finset.mem_Ico.mp hm).1
    (Finset.mem_Ico.mp hm).2 (sub_nonneg.mpr hu) le_rfl h hi), ← mul_div_assoc, Finset.mul_sum]

end Pendulum.Spherical
