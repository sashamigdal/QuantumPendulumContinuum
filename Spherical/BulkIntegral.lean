module

public import Spherical.BulkSample
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integration over both the mark and the scaled angle

At fixed nonzero field the Gaussian bound is independent of the mark.
It covers both the finite normalization and the prescription of
multiplying the unnormalized trace by p(ξ)/Z₀(ξ). The weight can vary
with N and need only be controlled inside the cutoff.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Set

def integratedBulk (finite : Bool) (N : ℕ) (d h : ℝ) (p : ℝ → ℝ) : ℂ :=
  (∑ m ∈ Finset.Ico 1 N, ∫ ξ in Ioi (0:ℝ), (p ξ : ℂ) * bulkSample finite N m d h ξ) / (N:ℂ)

def limitingBulk (h : ℝ) (p : ℝ → ℝ) : ℂ :=
  ∫ x in Ioo (0:ℝ) 1, ∫ ξ in Ioi (0:ℝ), (p ξ : ℂ) * (heatTrace calculus rotor x ξ h / freeMass ξ)

/-- Integration of the two-arc bulk, with the first cell omitted and
all other marks included. The envelope on the weights is only required
to be integrable against each decaying Gaussian. -/
theorem bulk_integral_limit (finite : Bool) {N : ℕ → ℕ} {d h : ℝ}
    {p : ℕ → ℝ → ℝ} {p₀ B : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hd : 0 < d) (hu : d ≤ Real.pi/4) (hh : h ≠ 0)
    (hp : ∀ᶠ n in atTop, Measurable (p n) ∧
      ∀ ξ : ℝ, 0 < ξ → ξ / Real.sqrt (N n) ≤ d → |p n ξ| ≤ B ξ)
    (hi : ∀ c : ℝ, 0 < c → IntegrableOn (fun ξ => B ξ * Real.exp (-c*ξ^2)) (Ioi 0))
    (ht : ∀ ξ : ℝ, 0 < ξ → Tendsto (fun n => p n ξ) atTop (𝓝 (p₀ ξ))) :
    Tendsto (fun n => integratedBulk finite (N n) d h (p n)) atTop (𝓝 (limitingBulk h p₀)) := by
  obtain ⟨c,hc,hg⟩ := bulkSample_bound hh
  let G := fun ξ => envelopeConstant * |B ξ * Real.exp (-c*ξ^2)|
  have hG : IntegrableOn G (Ioi 0) := (hi c hc).integrable.abs.const_mul _
  have hb : ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m → m < N n →
      ∀ ξ : ℝ, 0 < ξ → ‖(p n ξ : ℂ) * bulkSample finite (N n) m d h ξ‖ ≤ G ξ := by
    filter_upwards [hN.eventually (eventually_ge_atTop 32),he,hp] with n hn hev hpn
    intro m hm hl ξ hξ
    have hC := envelopeConstant_pos
    by_cases hd' : ξ / Real.sqrt (N n) ≤ d
    · have h₁ := (hpn.2 ξ hξ hd').trans (le_abs_self _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul h₁ (hg finite hn hev hm hl hu hξ) (norm_nonneg _) (abs_nonneg _)).trans ?_
      unfold G
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
    · simp only [bulkSample, hd', and_false, ite_false, mul_zero, norm_zero]
      unfold G
      positivity
  unfold integratedBulk limitingBulk
  apply mark_average (C := ∫ ξ in Ioi (0:ℝ), G ξ) hN
  · filter_upwards [hb] with n hn
    intro m hm hl
    exact norm_integral_le_of_norm_le hG.integrable
      ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ => hn m hm hl ξ hξ)
  intro x hx hy m hm
  have hv := marks_interior hN hx hy hm
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG.integrable ?_
  · filter_upwards [hN.eventually (eventually_ge_atTop 6),hv,hp] with n hn hvn hpn
    exact (hpn.1.complex_ofReal.mul
      (bulkSample_measurable finite hn hvn.1 hvn.2 hu h)).aestronglyMeasurable
  · filter_upwards [hv,hb] with n hvn hn
    exact (ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ => hn _ hvn.1 hvn.2 ξ hξ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact (ht ξ hξ).ofReal.mul (bulkSample_limit finite h hN he hx hy hξ hd hm)

/-- All real powers q > −1, including the four powers in the paper.
The two choices of normalization have the same integrated limit. -/
theorem power_bulk_limit (finite : Bool) {N : ℕ → ℕ} {d h q : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hd : 0 < d) (hu : d ≤ Real.pi/4) (hh : h ≠ 0) (hq : -1 < q) :
    Tendsto (fun n => integratedBulk finite (N n) d h (fun ξ => ξ^q)) atTop
      (𝓝 (limitingBulk h (fun ξ => ξ^q))) := by
  refine bulk_integral_limit finite (B := fun ξ => ξ^q) hN he hd hu hh ?_
    (fun _ hc => integrableOn_rpow_mul_exp_neg_mul_sq hc hq) (fun _ _ => tendsto_const_nhds)
  exact .of_forall fun _ => ⟨by fun_prop, fun ξ hξ _ => (abs_of_pos
    (Real.rpow_pos_of_pos hξ q)).le⟩

end Pendulum.Spherical
