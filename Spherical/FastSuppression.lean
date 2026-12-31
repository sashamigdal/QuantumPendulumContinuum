module

public import Spherical.PhysicalAngles

/-!
# A moving cutoff at the zero endpoint

For β ≥ N^(−2+2ε) the exponential in N√β beats every fixed power of
N, including the fourth power of the inverse radius scale. Below this
cutoff a bound of order N^g suffices down to N^(−R) when
(q+1)/2 + g < (2−2ε)(p+1). For smaller β even the raw N² bound
suffices if R is chosen so that (q+1)/2 + 2 < R(p+1).
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

private theorem tiny_scalar {n β t s g p r : ℝ}
    (hn : 1 ≤ n) (hb : 0 < β) (ht : β ≤ n^t)
    (hr : 0 ≤ r) (hs : s+g ≤ -t*r) :
    n^s * β^p * n^g ≤ β^(p-r) := by
  have hn' := zero_lt_one.trans_le hn
  have h : n^(s+g) * β^r ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hb.le ht hr) (by positivity)) ?_
    rw [← Real.rpow_mul hn'.le,← Real.rpow_add hn']
    exact (Real.rpow_le_rpow_of_exponent_le hn (show s+g+t*r ≤ 0 by
      linarith only [hs])).trans_eq (Real.rpow_zero _)
  rw [Real.rpow_sub hb,le_div_iff₀ (by positivity)]
  rw [Real.rpow_add hn'] at h
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hb p).le]

private theorem medium_scalar {n β ε c s : ℝ}
    (hn : 1 ≤ n) (he : 0 < ε) (hc : 0 < c) (ht : n^(-2+2*ε) ≤ β) :
    n^s * (n * (β^4)⁻¹ * Real.exp (-c*(n*Real.sqrt β))) ≤
      n^(s+9) * Real.exp (-c*n^ε) := by
  have hn' := zero_lt_one.trans_le hn
  have hb := (Real.rpow_pos_of_pos hn' (-2+2*ε)).trans_le ht
  have h₁ : (β^4)⁻¹ ≤ n^(8:ℝ) := by
    have h := (Real.rpow_le_rpow_of_exponent_le hn
      (show (-2:ℝ) ≤ -2+2*ε by linarith)).trans ht
    refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (by positivity) h 4) |>.trans_eq ?_) |> (by simpa only [one_div] using ·)
    rw [one_div,← Real.rpow_mul_natCast hn'.le,← Real.rpow_neg hn'.le]
    norm_num
  have h₂ : n^ε ≤ n*Real.sqrt β := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hn'.le)
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn'.le,mul_comm,← Real.rpow_add_one hn'.ne',
      show (-2+2*ε)*(1/2)+(1:ℝ) = ε by ring]
  have h₃ : n^s * (n * n^(8:ℝ)) = n^(s+9) := by
    rw [mul_comm n (n^(8:ℝ)),← Real.rpow_add_one hn'.ne',← Real.rpow_add hn']
    norm_num
  rw [← mul_assoc,← h₃]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hn'.le)
    (by positivity)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h₂ (by linarith)))
    (by positivity) (by positivity)

private theorem medium_vanish {N : ℕ → ℕ} {ε c : ℝ}
    (hN : Tendsto N atTop atTop) (he : 0 < ε) (hc : 0 < c) (s : ℝ) :
    Tendsto (fun n => (N n:ℝ)^(s+9) * Real.exp (-c*(N n:ℝ)^ε)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n => (N n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_iff.mpr hN)
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s+9)/ε) c hc).comp htop).congr'
    (.of_forall fun n => ?_)
  simp only [Function.comp_apply,← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) (N n)),
    mul_div_cancel₀ _ he.ne']

theorem fast_small_suppression {N : ℕ → ℕ} {d a ε p q g c B C : ℝ}
    {F : ℕ → ℝ → ℂ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (hd : 0 < d) (ha : 0 < a) (hp : -1 < p)
    (he : 0 < ε) (he' : ε < 1) (hg : (q+1)/2 + g < (2-2*ε)*(p+1))
    {R : ℝ} (hR : 2 ≤ R) (hR' : (q+1)/2 + 2 < R*(p+1))
    (hc : 0 < c) (hB : 0 < B) (hC : 0 < C)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun β => (ρ β:ℂ) * F n β)
      (volume.restrict (Ioo 0 d)))
    (hb : ∀ β ∈ Ioo (0:ℝ) d, |ρ β| ≤ B * β^p)
    (hraw : ∀ᶠ n in atTop, ∀ β ∈ Ioo (0:ℝ) d, ‖F n β‖ ≤ C * (N n:ℝ)^2)
    (htiny : ∀ᶠ n in atTop, ∀ β ∈ Ioo (0:ℝ) d, (N n:ℝ)^(-R) ≤ β →
      β ≤ (N n:ℝ)^(-2+2*ε) →
      ‖F n β‖ ≤ C * (N n:ℝ)^g)
    (hfast : ∀ᶠ n in atTop, ∀ β ∈ Ioo (0:ℝ) d, (N n:ℝ)^(-2+2*ε) ≤ β →
      ‖F n β‖ ≤ C * N n * (β^4)⁻¹ * Real.exp (-c*(N n*Real.sqrt β))) :
    (∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * F n β) (Ioo 0 d)) ∧
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo 0 d, (ρ β:ℂ) * F n β) atTop (𝓝 0) := by
  let s := (q+1)/2
  let r := max ((s+2)/R) (max 0 ((s+g)/(2-2*ε)))
  have hR₀ : 0 < R := by linarith
  have he₂ : 0 < 2-2*ε := by linarith
  have hr : 0 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hs : s+g ≤ -(-2+2*ε)*r := by
    rw [show -(-2+2*ε) = 2-2*ε by ring,mul_comm]
    exact (div_le_iff₀ he₂).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hsR : s+2 ≤ -(-R)*r := by
    rw [neg_neg,mul_comm]
    exact (div_le_iff₀ hR₀).mp (le_max_left _ _)
  have hr' : r < p+1 := by
    refine max_lt ((div_lt_iff₀ hR₀).mpr ?_) (max_lt (by linarith) ((div_lt_iff₀ he₂).mpr ?_))
    · unfold s
      linarith only [hR']
    · unfold s
      linarith only [hg]
  let A := fun n => (↑((N n:ℝ)^s/a):ℂ)
  let Y := fun n β => A n * ((ρ β:ℂ) * F n β)
  let G := fun β : ℝ => B*C/a * (β^(p-r) + β^p)
  let D := fun n => (N n:ℝ)^(s+9) * Real.exp (-c*(N n:ℝ)^ε)
  have hD : Tendsto D atTop (𝓝 0) := medium_vanish hN he hc s
  have hG : IntegrableOn G (Ioo 0 d) :=
    ((((intervalIntegral.integrableOn_Ioo_rpow_iff hd).mpr
      (show -1 < p-r by linarith)).integrable).add
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hd).mpr hp).integrable).const_mul _
  have hpos : ∀ᶠ n in atTop, 1 ≤ (N n:ℝ) :=
    (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop 1)
  have hbase (n : ℕ) (β : ℝ) (hβ : β ∈ Ioo 0 d) :
      ‖Y n β‖ ≤ (N n:ℝ)^s/a * (B*β^p * ‖F n β‖) := by
    unfold Y A
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb β hβ) (norm_nonneg _))
      (by positivity)
  have hmed : ∀ᶠ n in atTop, ∀ β ∈ Ioo (0:ℝ) d, (N n:ℝ)^(-2+2*ε) ≤ β →
      ‖Y n β‖ ≤ B*C/a * β^p * D n := by
    filter_upwards [hfast,hpos] with n hfn hn
    intro β hβ ht
    have hβ' := hβ.1
    refine (hbase n β hβ).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hfn β hβ ht) (by positivity)) (by positivity)).trans ?_)
    unfold D
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (medium_scalar (s := s) hn he hc ht)
      (by positivity : 0 ≤ B*C/a * β^p))
    exact le_of_eq (by ring)
  have hym : ∀ᶠ n in atTop, AEStronglyMeasurable (Y n) (volume.restrict (Ioo 0 d)) :=
    hm.mono fun n hn => hn.const_mul _
  have hyg : ∀ᶠ n in atTop, ∀ᵐ β ∂volume.restrict (Ioo 0 d), ‖Y n β‖ ≤ G β := by
    filter_upwards [hpos,hraw,htiny,hmed,hD.eventually_le_const zero_lt_one]
      with n hn hrn htn hmn hd'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    have hβ' := hβ.1
    unfold G
    rw [mul_add]
    rcases le_total β ((N n:ℝ)^(-2+2*ε)) with ht | ht
    · have tiny {t u : ℝ} (hcut : β ≤ (N n:ℝ)^t) (hsu : s+u ≤ -t*r)
          (hfu : ‖F n β‖ ≤ C * (N n:ℝ)^u) : ‖Y n β‖ ≤ B*C/a * β^(p-r) := by
        refine (hbase n β hβ).trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfu (by positivity)) (by positivity)).trans ?_)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (tiny_scalar (p := p) hn hβ' hcut hr hsu)
          (by positivity : 0 ≤ B*C/a))
        exact le_of_eq (by ring)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rcases le_total β ((N n:ℝ)^(-R)) with hu | hu
      · apply tiny hu hsR
        simpa using hrn β hβ
      · exact tiny ht hs (htn β hβ hu ht)
    · exact le_add_of_nonneg_of_le (by positivity) ((hmn β hβ ht).trans
        (mul_le_of_le_one_right (by positivity) hd'))
  constructor
  · filter_upwards [hym,hyg,hpos] with n hm' hg' hn
    have h := (hG.integrable.mono' hm' hg').div_const (A n)
    have hn' := zero_lt_one.trans_le hn
    have ha' : A n ≠ 0 := by unfold A; exact_mod_cast (show (N n:ℝ)^s / a ≠ 0 by positivity)
    simpa only [IntegrableOn,Y,mul_div_cancel_left₀ _ ha'] using h
  · simp_rw [← integral_const_mul]
    rw [← show (∫ _β in Ioo 0 d, (0:ℂ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence G hym hyg hG.integrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    have hlim := hD.const_mul (B*C/a * β^p)
    rw [mul_zero] at hlim
    have hcut : Tendsto (fun n => (N n:ℝ)^(-2+2*ε)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop he₂).comp
        (tendsto_natCast_atTop_iff.mpr hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)
      rw [show (-2:ℝ)+2*ε = -(2-2*ε) by ring]
      exact ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hmed,hcut.eventually_le_const hβ.1] with n hm' ht
    exact hm' β hβ ht

end Pendulum.Spherical
