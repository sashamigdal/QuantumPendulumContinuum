module

public import Spherical.FieldPair

/-!
# Field derivative of a whole arc

A telescoping expansion inserts the divided difference of one pair
at each possible position. Taking the limit gives the time integral
of the differentiated potential between the two rotor evolutions.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory Finset ContinuousLinearMap

theorem response_cont (b t : ℝ) (v : Modes) :
    ContinuousOn (fun u => rotor b (t-u) (fieldPotential b (rotor b u v))) (Icc 0 t) := by
  intro u hu
  let y := fun s => fieldPotential b (rotor b s v)
  have hy : ContinuousWithinAt y (Icc 0 t) u :=
    ((fieldPotential b).continuous.continuousAt.comp_continuousWithinAt
      ((rotor_continuous b v u hu.1).mono Icc_subset_Ici_self))
  have ht : Tendsto (fun s => t-s) (𝓝[Icc 0 t] u) (𝓝[Ici 0] (t-u)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_nonneg.mpr hs.2
  have h₁ := (rotor_continuous b (y u) _ (sub_nonneg.mpr hu.2)).tendsto.comp ht
  have h₂ : Tendsto (fun s => rotor b (t-s) (y s - y u)) (𝓝[Icc 0 t] u) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp hy.tendsto)
    exact .of_forall fun _ => contraction (rotor_contraction _ _) _
  change Tendsto (fun s => rotor b (t-s) (y s)) _ (𝓝 (rotor b (t-u) (y u)))
  simpa only [zero_add, Function.comp_apply, map_sub, sub_add_cancel] using h₂.add h₁

/-- Insertion of the derivative −b(1−Z²)/8 of the bounded part of
the evolution generator, integrated over its position in the arc. -/
def rotorResponse (b t : ℝ) : Op :=
  if ht : 0 ≤ t then
    let hi := fun v => (response_cont b t v).intervalIntegrable_of_Icc (μ := volume) ht
    let L : Modes →ₗ[ℂ] Modes :=
      { toFun := fun v => ∫ u in (0:ℝ)..t, rotor b (t-u) (fieldPotential b (rotor b u v))
        map_add' := fun v w => by
          simp only [map_add]
          exact intervalIntegral.integral_add (hi v) (hi w)
        map_smul' := fun z v => by
          simp only [map_smul, RingHom.id_apply]
          exact intervalIntegral.integral_smul _ _ }
    L.mkContinuous (‖fieldPotential b‖ * t) (by
      intro v
      change ‖∫ u in (0:ℝ)..t, rotor b (t-u) (fieldPotential b (rotor b u v))‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖fieldPotential b‖ * ‖v‖) ?_).trans_eq ?_
      · intro u _
        exact (contraction (rotor_contraction _ _) _).trans
          (((fieldPotential b).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (contraction (rotor_contraction _ _) _) (norm_nonneg _)))
      · rw [sub_zero, abs_of_nonneg ht]
        ring)
  else 0

theorem rotorResponse_apply (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Modes) :
    rotorResponse b t v = ∫ u in (0:ℝ)..t, rotor b (t-u) (fieldPotential b (rotor b u v)) := by
  rw [rotorResponse, dite_eq_left ht]
  rfl

def fieldSlope (F : ℝ → Op) (c : ℝ) : Op := c⁻¹ • (F c - F 0)

private theorem fieldSlope_apply (d b : ℝ) (hd : 0 < d) {c : ℝ} (hc : c ≠ 0) (r : ℕ)
    (v : Modes) :
    fieldSlope (fun z => pair d (b+z) ^ r) c v =
      (2*d^2) • ∑ i ∈ range r, (pair d (b+c) ^ (r-1-i))
        (pairSlope d b c ((pair d b ^ i) v)) := by
  rw [fieldSlope, add_zero, smul_apply, sub_apply, first_defect (pairSlope_eq hd b c),
    add_sub_cancel_left, mul_smul, inv_smul_smul₀ hc]

private theorem fieldSlope_norm (d b : ℝ) (hd : 0 < d) {c : ℝ} (hc : c ≠ 0) (r : ℕ) :
    ‖fieldSlope (fun z => pair d (b+z) ^ r) c‖ ≤ (r * (2*d^2)) * ‖pairSlope d b c‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [fieldSlope_apply _ _ hd hc, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _
    (n := fun _ => ‖pairSlope d b c‖ * ‖v‖) ?_) (by positivity : 0 ≤ 2*d^2)).trans_eq ?_
  · intro i _
    exact (contraction (power_bound (pair_norm _ _) _) _).trans
      (((pairSlope d b c).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (contraction (power_bound (pair_norm _ _) _) _) (norm_nonneg _)))
  · rw [sum_const, card_range, nsmul_eq_mul]
    ring

variable {δ b c : ℕ → ℝ} {b₀ t : ℝ} {r : ℕ → ℕ}

theorem pairPowerStrong (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t)) :
    Strong (fun n => pair (δ n) (b n) ^ r n) (rotor b₀ t) :=
  ⟨⟨1, .of_forall fun _ => power_bound (pair_norm _ _) _⟩,
    pair_strong ht hd hp hb (clock.congr' (.of_forall fun _ => by ring))⟩

theorem arcSlope_strong (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    (hc : Tendsto c atTop (𝓝[≠] 0)) :
    Strong (fun n => fieldSlope (fun z => pair (δ n) (b n+z) ^ r n) (c n))
      (rotorResponse b₀ t) := by
  have ⟨hc₀,hc'⟩ := tendsto_nhdsWithin_iff.mp hc
  have hbc := hb.add hc₀
  rw [add_zero] at hbc
  have hs := pairSlope_strong hd hp hb hc₀
  obtain ⟨C,hC⟩ := hs.bound
  refine ⟨⟨(t+1)*C, ?_⟩, fun v => ?_⟩
  · filter_upwards [hp,hc',hC,clock.eventually_le_const (by linarith : t < t+1)] with n hn hn' h₁ h₂
    exact (fieldSlope_norm _ _ hn hn' _).trans (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity))
  · let P := fun n => pair (δ n) (b n + c n)
    let R := fun n => pair (δ n) (b n)
    let g := fun n i => (P n ^ (r n-1-i)) (pairSlope (δ n) (b n) (c n) ((R n ^ i) v))
    have hlim : Tendsto (fun n => 2 * (δ n)^2) atTop (𝓝 0) := by
      simpa using (hd.pow 2).const_mul 2
    rw [rotorResponse_apply b₀ ht]
    refine (riemann_limit hlim (hp.mono fun _ hn => by positivity) clock ht _ g
      (response_cont _ _ _) ⟨C*‖v‖, ?_⟩ ?_).congr' ?_
    · filter_upwards [hC] with n hn i _
      exact (contraction (power_bound (pair_norm _ _) _) _).trans
        (((pairSlope _ _ _).le_opNorm _).trans (mul_le_mul hn
          (contraction (power_bound (pair_norm _ _) _) _) (norm_nonneg _) ((norm_nonneg _).trans hn)))
    · intro u hu i hir hi
      have hrest := clock_rest hlim clock hi hir
      exact (pairPowerStrong (sub_nonneg.mpr hu.2.le) hd hp hbc hrest).vary
        (hs.vary ((pairPowerStrong hu.1.le hd hp hb hi).point v))
    · filter_upwards [hp,hc'] with n hn hn'
      exact (fieldSlope_apply _ _ hn hn' _ _).symm

end Pendulum.Spherical
