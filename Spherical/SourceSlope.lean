module

public import Spherical.MeanSquare

/-!
# Differentiation with a transverse source

A real source may point in any direction. The error in its first
difference quotient is controlled by a second moment of the sum of
unit directions, uniformly in the choice of the source axis.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

private theorem exp_remainder (z s : ℝ) :
    ‖Complex.exp (z * (Complex.I * (s:ℂ))) - 1 - z * (Complex.I * (s:ℂ))‖ ≤ 3*z^2*s^2 := by
  let w := (z:ℂ) * (Complex.I * (s:ℂ))
  have h : ‖w‖^2 = z^2*s^2 := by simp [w,mul_pow]
  have h' : ‖Complex.exp w‖ = 1 := by simp [w,Complex.norm_exp]
  change ‖Complex.exp w - 1 - w‖ ≤ _
  by_cases hw : ‖w‖ ≤ 1
  · linarith only [Complex.norm_exp_sub_one_sub_id_le hw,h,sq_nonneg ‖w‖]
  · have hl := (norm_sub_le (Complex.exp w - 1) w).trans
      (add_le_add_left (norm_sub_le (Complex.exp w) 1) _)
    rw [h',norm_one] at hl
    nlinarith only [hl,hw,h]

theorem source_remainder {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (e : Point) (z : ℝ) :
    ‖sourceIntegral β hb N hs F e z - sourceIntegral β hb N hs F e 0 -
      (z:ℂ) * deriv (sourceIntegral β hb N hs F e) 0‖ ≤
    3*z^2*‖F‖ * ∫ X, (directionSum N e X)^2 ∂closedPathMeasure β hb N hs := by
  let μ := closedPathMeasure β hb N hs
  have hi (G : C(Polygon N,ℂ)) (t : ℂ) : Integrable
      (fun X => Complex.exp (t * (Complex.I * (directionSum N e X:ℂ))) * G X) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold directionSum; fun_prop) (.of_compactSpace _)
  have hd : Integrable (fun X => (directionSum N e X)^2) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold directionSum; fun_prop) (.of_compactSpace _)
  rw [(sourceIntegral_hasDerivAt _ hb N hs F e 0).deriv]
  unfold sourceIntegral
  rw [← integral_sub (hi F z) (hi F 0), ← integral_const_mul, ← integral_sub
    ((hi F z).sub' (hi F 0)) ((hi _ 0).const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hd.const_mul _) (.of_forall fun X => ?_)
  simp only [zero_mul,Complex.exp_zero,one_mul,mul_apply,directionGenerator,ContinuousMap.coe_mk,
    ← mul_assoc]
  have h := mul_le_mul (exp_remainder z (directionSum N e X)) (F.norm_coe_le_norm X)
    (norm_nonneg _) (by positivity)
  rw [← norm_mul] at h
  convert h using 1 <;> ring_nf

/-- A common quadratic error suffices to exchange the derivative
and the limit. The limiting function is only given pointwise. -/
theorem slope_of_remainder {f : ℕ → ℝ → ℂ} {d : ℕ → ℂ} {g : ℝ → ℂ} {K : ℝ}
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (he : ∀ᶠ n in atTop, ∀ z : ℝ, ‖f n z - f n 0 - (z:ℂ) * d n‖ ≤ K*z^2) :
    DifferentiableAt ℝ g 0 ∧ Tendsto d atTop (𝓝 (deriv g 0)) := by
  let q := fun n (z : ℝ) => z⁻¹ • (f n z - f n 0)
  have hq (z : ℝ) (hz : z ≠ 0) :
      ∀ᶠ n in atTop, dist (q n z) (d n) ≤ K * |z| := by
    filter_upwards [he] with n hn
    rw [dist_eq_norm, show q n z - d n = z⁻¹ • (f n z - f n 0 - (z:ℂ)*d n) by
      simp only [q,Complex.real_smul,Complex.ofReal_inv]
      field_simp, norm_smul, Real.norm_eq_abs, abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hz)]
    exact (hn z).trans_eq (by rw [mul_left_comm,← sq,sq_abs])
  have hc : CauchySeq d := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he' : Tendsto (fun z : ℝ => K * |z|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from
          nhdsWithin_le_nhds).abs.const_mul K
    obtain ⟨z,hz,hl⟩ := ((show ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and
      (he'.eventually_lt_const (show 0 < ε/3 by positivity))).exists
    have hu : Tendsto (fun n => q n z) atTop (𝓝 (z⁻¹ • (g z-g 0))) :=
      ((ht z).sub (ht 0)).const_smul _
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε/3) (by positivity)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hq z hz)
    refine ⟨max N M, fun i hi j hj => ?_⟩
    have h₁ := hM i (by omega)
    have h₂ := hM j (by omega)
    rw [dist_comm] at h₁
    linarith [dist_triangle (d i) (q i z) (d j), dist_triangle (q i z) (q j z) (d j),
      hN i (by omega) j (by omega)]
  obtain ⟨D,hD⟩ := cauchySeq_tendsto_of_complete hc
  have hg : HasDerivAt g D 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun z : ℝ => K * |z|) (𝓝[≠] 0) (𝓝 0) by
        simpa using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from
          nhdsWithin_le_nhds).abs.const_mul K)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact le_of_tendsto ((((ht z).sub (ht 0)).const_smul z⁻¹).dist hD) (hq z hz)
  exact ⟨hg.differentiableAt,by rwa [hg.deriv]⟩

end Pendulum.Spherical
