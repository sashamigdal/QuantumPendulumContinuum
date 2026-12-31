module

public import Spherical.BulkIntegral

/-!
# Strict positivity of the integrated bulk denominator

First pass the Gaussian bound to the continuum. The positive integrand
is then integrable in ξ for every interior mark, and the angle integral
is bounded uniformly in the mark. This rules out a vanishing denominator
after the two integrations.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Set
open scoped ComplexOrder

theorem continuum_ratio_envelope {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {x ξ : ℝ}, 0 < x → x < 1 → 0 < ξ →
      ‖heatTrace calculus rotor x ξ h / freeMass ξ‖ ≤ envelopeConstant * Real.exp (-c*ξ^2) := by
  obtain ⟨c,hc,hg⟩ := bulkSample_bound hh
  let N := fun n : ℕ => 2*n
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by unfold N; omega) tendsto_id
  have he : ∀ᶠ n in atTop, Even (N n) := .of_forall fun _ => even_two_mul _
  refine ⟨c,hc,?_⟩
  intro x ξ hx hy hξ
  have hm := mark_floor_limit hN hx
  refine le_of_tendsto (bulkSample_limit true h hN he hx hy hξ
    (by positivity : 0 < Real.pi/4) hm).norm ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 32), he, marks_interior hN hx hy hm]
    with n hn hev hi
  exact hg true hn hev hi.1 hi.2 le_rfl hξ

private theorem integral_strict {s : Set ℝ} (hs : MeasurableSet s) (hv : 0 < volume s)
    {f : ℝ → ℂ} (hi : IntegrableOn f s) (hp : ∀ x ∈ s, 0 < f x) :
    0 < ∫ x in s, f x := by
  have hr : ∀ x ∈ s, 0 < (f x).re := fun x hx => (Complex.pos_iff.mp (hp x hx)).1
  have hi' : Integrable (fun x => (f x).re) (volume.restrict s) := hi.integrable.re
  have h₀ : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict s] (fun x => (f x).re) :=
    (ae_restrict_mem hs).mono fun x hx => (hr x hx).le
  have hpos : 0 < ∫ x in s, (f x).re := by
    refine (integral_pos_iff_support_of_nonneg_ae h₀ hi').mpr ?_
    rw [← Measure.restrict_apply_self (volume : Measure ℝ) s] at hv
    exact hv.trans_le (measure_mono fun x hx => (hr x hx).ne')
  have he : ∫ x in s, f x = ((∫ x in s, (f x).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun hs fun x hx => Complex.ext rfl ?_
    exact (Complex.pos_iff.mp (hp x hx)).2.symm
  rw [he]
  exact Complex.pos_iff.mpr ⟨hpos, rfl⟩

def bulkDensity (h q : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.2^q : ℝ) : ℂ) * (heatTrace calculus rotor p.1 p.2 h / freeMass p.2)

private theorem density_continuous (h q : ℝ) :
    ContinuousOn (bulkDensity h q) (Ioo 0 1 ×ˢ Ioi 0) := by
  have hp : ContinuousOn (fun p : ℝ × ℝ => p.2^q) (Ioo 0 1 ×ˢ Ioi 0) :=
    continuous_snd.continuousOn.rpow_const fun _ hx => Or.inl (ne_of_gt hx.2)
  have ht := traceLimits_continuous.comp (s := Ioo 0 1 ×ˢ Ioi 0)
    (f := fun p : ℝ × ℝ => (p.1,p.2,h)) (by fun_prop)
    (fun _ hp => ⟨hp.1.1,hp.1.2,hp.2⟩)
  refine (hp.ofReal.mul ht.snd.snd).congr ?_
  intro p hx
  simp only [Function.comp_apply, Pi.mul_apply, bulkDensity, traceLimits,
    (normalization hx.1.1 hx.1.2 hx.2).1, freeMass]
  rfl

private theorem density_pos (h q : ℝ) {x ξ : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hξ : 0 < ξ) :
    0 < bulkDensity h q (x,ξ) := by
  have ht := Complex.pos_iff.mp (heatTrace_pos hx.1 hx.2 hξ h)
  have he : heatTrace calculus rotor x ξ h = ((heatTrace calculus rotor x ξ h).re : ℂ) :=
    Complex.ext rfl ht.2.symm
  change 0 < ((ξ^q : ℝ) : ℂ) * (heatTrace calculus rotor x ξ h / freeMass ξ)
  rw [he, freeMass, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  exact Complex.pos_iff.mpr ⟨mul_pos (Real.rpow_pos_of_pos hξ q)
    (div_pos ht.1 (freeMass_pos hξ)), rfl⟩

/-- Strict positivity in the real order on ℂ, hence reality and nonvanishing. -/
theorem limitingBulk_pos {h q : ℝ} (hh : h ≠ 0) (hq : -1 < q) :
    0 < limitingBulk h (fun ξ => ξ^q) := by
  obtain ⟨c,hc,hg⟩ := continuum_ratio_envelope hh
  let G := fun ξ : ℝ => envelopeConstant * (ξ^q * Real.exp (-c*ξ^2))
  have hG : IntegrableOn G (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hc hq).integrable.const_mul _
  let X := Ioo (0:ℝ) 1
  let Y := Ioi (0:ℝ)
  have hm : AEStronglyMeasurable (bulkDensity h q)
      ((volume.restrict X).prod (volume.restrict Y)) := by
    rw [Measure.prod_restrict]
    exact (density_continuous h q).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioi)
  have hb (x : ℝ) (hx : x ∈ X) :
      ∀ᵐ ξ ∂volume.restrict Y, ‖bulkDensity h q (x,ξ)‖ ≤ G ξ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet Y from measurableSet_Ioi)] with ξ hξ
    change 0 < ξ at hξ
    dsimp only [bulkDensity, G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hξ q),
      mul_left_comm envelopeConstant]
    exact mul_le_mul_of_nonneg_left (hg hx.1 hx.2 hξ) (Real.rpow_pos_of_pos hξ q).le
  change 0 < ∫ x in X, ∫ ξ in Y, bulkDensity h q (x,ξ)
  refine integral_strict measurableSet_Ioo (isOpen_Ioo.measure_pos _
    (Set.nonempty_Ioo.mpr zero_lt_one)) ?_ ?_
  · apply Integrable.of_bound hm.integral_prod_right' (∫ ξ in Y, G ξ)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      norm_integral_le_of_norm_le hG.integrable (hb x hx)
  · intro x hx
    refine integral_strict measurableSet_Ioi (by rw [Real.volume_Ioi]; exact bot_lt_top)
      (hG.integrable.mono' ?_ (hb x hx)) (fun _ hξ => density_pos h q hx hξ)
    exact ((density_continuous h q).comp (f := fun ξ => (x,ξ)) (by fun_prop)
      (fun _ hξ => ⟨hx,hξ⟩)).aestronglyMeasurable measurableSet_Ioi

end Pendulum.Spherical
