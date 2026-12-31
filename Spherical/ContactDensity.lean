module

public import Spherical.AllContact
public import Spherical.BulkIntegral

/-!
# Absolute convergence of the continuum contact density

The finite bound passes to both parity branches on the open domain.
Its product of an integrable endpoint singularity and a Gaussian times
the angular power permits either order of integration. The free
normalization depends only on the scaled angle.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

/-- The limiting estimate before summing over parity. -/
theorem vorticity_continuum_decay {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {x ξ : ℝ}, 0 < x → x < 1 → 0 < ξ → ∀ b : Bool,
      ‖(vorticityLimits b (x,ξ,h)).2‖ ≤ C * markMajorant x * Real.exp (-c*ξ^2) := by
  obtain ⟨C,c,hC,hc,hg⟩ := vorticity_decay (by positivity : 0 < Real.pi/2) hh
  refine ⟨C,c,hC,hc,?_⟩
  intro x ξ hx hy hξ b
  let j := fun n : ℕ => n+3
  let N := fun n => 2*j n
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ j n by unfold j; omega) tendsto_id
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show j n ≤ N n by unfold N; omega) hj
  have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hn (n) : 0 < (N n:ℝ) := by unfold N j; positivity
  let r : ℕ := if b then 0 else 1
  let m := fun n => 2*⌊x*j n⌋₊ + r
  have hpar (n) : evenMark (m n) = b := by cases b <;> simp [m,r,evenMark]
  have hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x) := by
    have h := (mark_floor_limit hj hx).add (hN'.const_div_atTop r)
    rw [add_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    simp only [N,m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  let β := fun n => Real.pi - min (Real.pi/2) (ξ / Real.sqrt (N n))
  have hv (n) : Real.pi/2 ≤ β n := by
    unfold β
    linarith only [min_le_left (Real.pi/2) (ξ / Real.sqrt (N n))]
  have hb (n) : 0 < β n ∧ β n < Real.pi :=
    ⟨(by positivity : 0 < Real.pi/2).trans_le (hv n), sub_lt_self _
      (lt_min (by positivity) (div_pos hξ (Real.sqrt_pos.mpr (hn n))))⟩
  have hs (n) : 6 ≤ N n := by unfold N j; omega
  have he (n) : Even (N n) := even_two_mul _
  have hβ : ∀ᶠ n in atTop, Real.pi-β n = ξ / Real.sqrt (N n) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hN').const_div_atTop ξ).eventually_le_const
      (by positivity : 0 < Real.pi/2)] with n hn'
    exact (sub_sub_cancel _ _).trans (min_eq_right hn')
  have hlim : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ) :=
    (scaled_mesh hN ξ).congr' (hβ.mono fun _ hn => congrArg (_ * ·) hn.symm)
  have h₁ := (vorticity_limit (fun _ => north) hb hs he hN (.of_forall hpar)
    hx hy hξ hm hlim (tendsto_const_nhds (x := h))).2
  have hp : 0 < min x (1-x) := lt_min hx (sub_pos.mpr hy)
  have h₂ := ((show ContinuousAt markMajorant x by
    unfold markMajorant; fun_prop (disch := positivity)).tendsto.comp hm).const_mul C
  refine le_of_tendsto_of_tendsto h₁.norm (h₂.mul_const (Real.exp (-c*ξ^2))) ?_
  filter_upwards [hN.eventually hg,marks_interior hN hx hy hm,hβ] with n hgn hmn hβn
  have ht := hgn (he n) (hs n) (m n) (β n) (hb n) north (hv n) hmn.1 hmn.2
  rw [hβn,div_pow,Real.sq_sqrt (hn n).le,mul_div_cancel₀ _ (hn n).ne',mul_right_comm] at ht
  exact ht

theorem markMajorant_integrable :
    IntegrableOn markMajorant (Ioo (0:ℝ) 1) := by
  have hi : IntegrableOn (fun x => 1 / Real.sqrt x) (Ioo (0:ℝ) 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))
    refine h.congr_fun ?_ measurableSet_Ioo
    intro x hx
    dsimp only
    rw [Real.rpow_neg hx.1.le,Real.sqrt_eq_rpow,one_div,one_div]
  have hj : IntegrableOn (fun x => 1 / Real.sqrt (1-x)) (Ioo (0:ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi
    simpa using (hl.comp_sub_left 1).symm
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine (h₁.integrable.add (hi.integrable.add hj)).mono'
    (show Measurable markMajorant by unfold markMajorant; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (markMajorant_one _))]
  simp only [Pi.add_apply,markMajorant]
  rcases min_choice x (1-x) with h | h <;> rw [h] <;>
    linarith [show 0 ≤ 1/Real.sqrt x by positivity,show 0 ≤ 1/Real.sqrt (1-x) by positivity]

/-- For every positive scaled angle the unweighted integral over marks
exists separately for each branch. -/
theorem contact_mark_integrable {h ξ : ℝ} (hh : h ≠ 0) (hξ : 0 < ξ) (b : Bool) :
    IntegrableOn (fun x => (vorticityLimits b (x,ξ,h)).2) (Ioo (0:ℝ) 1) := by
  obtain ⟨C,c,_,_,hg⟩ := vorticity_continuum_decay hh
  have hc := ((vorticityLimits_continuous b).comp (s := Ioo (0:ℝ) 1)
    (f := fun x => (x,ξ,h)) (by fun_prop) (fun _ hx => ⟨hx.1,hx.2,hξ⟩)).snd
  refine ((markMajorant_integrable.integrable.const_mul C).mul_const (Real.exp (-c*ξ^2))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hg hx.1 hx.2 hξ b

private theorem density_identity (q h : ℝ) (b : Bool) {x ξ : ℝ}
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    (↑(ξ^q):ℂ) / freeMass ξ * pairHeatTrace b x ξ h =
      (↑(ξ^q):ℂ) * (vorticityLimits b (x,ξ,h)).2 := by
  simp only [vorticityLimits,(normalization hx hy hξ).1,freeMass]
  ring

/-- Absolute integrability on the joint mark and angle domain, for
either parity separately. -/
theorem contact_density_integrable {q h : ℝ} (hq : -1 < q) (hh : h ≠ 0) (b : Bool) :
    Integrable (fun z : ℝ × ℝ => (↑(z.2^q):ℂ) / freeMass z.2 * pairHeatTrace b z.1 z.2 h)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  obtain ⟨C,c,hC,hc,hg⟩ := vorticity_continuum_decay hh
  let S := Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
  have hs : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioi
  have hp : ContinuousOn (fun z : ℝ × ℝ => z.2^q) S :=
    continuous_snd.continuousOn.rpow_const fun _ hz => Or.inl (ne_of_gt hz.2)
  have ht := (vorticityLimits_continuous b).comp (s := S)
    (f := fun z : ℝ × ℝ => (z.1,z.2,h)) (by fun_prop)
    (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩)
  have hct : ContinuousOn (fun z : ℝ × ℝ =>
      (↑(z.2^q):ℂ) / freeMass z.2 * pairHeatTrace b z.1 z.2 h) S := by
    refine (hp.ofReal.mul ht.snd).congr ?_
    intro z hz
    exact density_identity q h b hz.1.1 hz.1.2 hz.2
  refine ((markMajorant_integrable.integrable.const_mul C).mul_prod
    (integrableOn_rpow_mul_exp_neg_mul_sq hc hq).integrable).mono' ?_ ?_
  · rw [Measure.prod_restrict]
    exact hct.aestronglyMeasurable hs
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hs] with z hz
    have hξ : 0 < z.2 := hz.2
    rw [density_identity q h b hz.1.1 hz.1.2 hξ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hξ q)]
    exact (mul_le_mul_of_nonneg_left (hg hz.1.1 hz.1.2 hξ b) (by positivity)).trans_eq (by ring)

/-- Both orders of the contact integral agree, with the weight
ξ^q/Z₀(ξ) acting on the unnormalized heat traces. -/
theorem contact_density_order {q h : ℝ} (hq : -1 < q) (hh : h ≠ 0) :
    (∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ) =
      ∫ x in Ioo (0:ℝ) 1, ∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) / freeMass ξ *
        ((pairHeatTrace true x ξ h + pairHeatTrace false x ξ h)/2) := by
  let F (x ξ : ℝ) := (↑(ξ^q):ℂ) / freeMass ξ *
    ((pairHeatTrace true x ξ h + pairHeatTrace false x ξ h)/2)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (((contact_density_integrable hq hh true).add
      (contact_density_integrable hq hh false)).div_const 2).congr (.of_forall fun z => ?_)
    simp only [F,Function.uncurry,Pi.add_apply,mul_div_assoc',
      mul_add]
  rw [integral_integral_swap hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  rw [limitingContactWindow,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [F,one_apply,one_mul,mul_div_assoc',mul_add,density_identity q h true hx.1 hx.2 hξ,
    density_identity q h false hx.1 hx.2 hξ]

end Pendulum.Spherical
