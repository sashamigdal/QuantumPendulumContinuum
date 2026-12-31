module

public import Spherical.TiltDuhamel

/-!
# Differentiation of the heat operator along an arbitrary real axis

In the potential derivative the projection onto the tangent plane
gives e·north minus the product of the two coordinate functions.
The source derivative converges in operator norm on each arc.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory ContinuousLinearMap

def tiltRate (e : Point) (a : ℝ) : Op :=
  (-a/8:ℝ) • (inner ℝ north.val e.val • (1:Op) - latitude * coordOp e)

theorem tiltPotential_deriv (e : Point) (a : ℝ) :
    HasDerivAt (tiltPotential e a) (tiltRate e a) 0 := by
  have he (z : ℝ) : tiltPotential e a z =
      (-1/16:ℝ) • ((a^2 + 2*(a*(z*inner ℝ north.val e.val)) + z^2) • (1:Op) -
        (a • latitude + z • coordOp e) * (a • latitude + z • coordOp e)) := by
    rw [tiltPotential,← Complex.ofReal_pow,norm_add_sq_real,norm_smul,norm_smul,
      point_norm,point_norm,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right,sq (a • latitude + z • coordOp e),
      ← Complex.coe_smul (-1/16:ℝ),
      ← Complex.coe_smul (a^2 + 2*(a*(z*inner ℝ north.val e.val)) + z^2)]
    push_cast
    rfl
  have h := (hasDerivAt_id' (0:ℝ))
  have h₁ := ((((h.mul_const (inner ℝ north.val e.val)).const_mul a).const_mul 2).const_add (a^2)).add
    (h.pow 2)
  have h₂ := (h.smul_const (coordOp e)).const_add (a • latitude)
  have h₃ := ((h₁.smul_const (1:Op)).sub (h₂.fun_mul h₂)).const_smul (-1/16:ℝ)
  have hc : coordOp e * latitude = latitude * coordOp e := by
    rw [← latitude_matrix]
    exact (vertexOp_mul _ _).symm.trans (by rw [mul_comm]; exact vertexOp_mul _ _)
  rw [funext he]
  convert h₃ using 1
  simp only [tiltRate,zero_mul,mul_zero,add_zero,one_smul,zero_smul,
    smul_mul_assoc,mul_smul_comm,hc,Nat.cast_ofNat,show 2-1=1 by rfl,pow_one]
  module

def tiltInsert (e : Point) (a z t : ℝ) (W : Op) : Op :=
  if ht : 0 ≤ t then
    let hi := fun v => (tilt_insert_cont e a z t W v).intervalIntegrable_of_Icc (μ := volume) ht
    let L : Modes →ₗ[ℂ] Modes :=
      { toFun := fun v => ∫ u in (0:ℝ)..t, tiltedRotor e a (t-u) z (W (rotor a u v))
        map_add' := fun v w => by
          simp only [map_add]
          exact intervalIntegral.integral_add (hi v) (hi w)
        map_smul' := fun c v => by
          simp only [map_smul,RingHom.id_apply]
          exact intervalIntegral.integral_smul _ _ }
    L.mkContinuous (‖W‖ * t) (by
      intro v
      change ‖∫ u in (0:ℝ)..t, tiltedRotor e a (t-u) z (W (rotor a u v))‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖W‖ * ‖v‖) ?_).trans_eq ?_
      · intro u _
        exact (contraction (dysonOp_norm _ _) _).trans
          ((W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (contraction (rotor_contraction _ _) _) (norm_nonneg _)))
      · rw [sub_zero,abs_of_nonneg ht]
        ring)
  else 0

theorem tiltInsert_apply (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 ≤ t) (W : Op) (v : Modes) :
    tiltInsert e a z t W v = ∫ u in (0:ℝ)..t, tiltedRotor e a (t-u) z (W (rotor a u v)) := by
  rw [tiltInsert,dite_eq_left ht]
  rfl

private theorem diff_bound (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖tiltedRotor e a t z - rotor a t‖ ≤ t*‖tiltPotential e a z - potential a‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [tiltedRotor_difference e a z ht]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖tiltPotential e a z - potential a‖ * ‖v‖) ?_).trans_eq ?_
  · intro u _
    exact (contraction (dysonOp_norm _ _) _).trans
      (((tiltPotential e a z - potential a).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (contraction (rotor_contraction _ _) _) (norm_nonneg _)))
  · rw [sub_zero,abs_of_nonneg ht]
    ring

theorem tiltedRotor_continuousAt (e : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (tiltedRotor e a t) 0 := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tiltPotential_deriv e a).continuousAt.tendsto).const_mul t
  rw [tiltPotential_zero,mul_zero] at h
  rw [ContinuousAt,tiltedRotor_zero]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun z => diff_bound e a z ht) h)

private theorem insert_bound (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 ≤ t) (W V : Op) :
    ‖tiltInsert e a z t W - tiltInsert e a 0 t V‖ ≤
      (t*‖tiltPotential e a z - potential a‖*‖W‖ + ‖W-V‖)*t := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,tiltInsert_apply e a z ht,tiltInsert_apply e a 0 ht,
    ← intervalIntegral.integral_sub ((tilt_insert_cont _ _ _ _ _ _).intervalIntegrable_of_Icc ht)
      ((tilt_insert_cont _ _ _ _ _ _).intervalIntegrable_of_Icc ht)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (t*‖tiltPotential e a z - potential a‖*‖W‖ + ‖W-V‖)*‖v‖) ?_).trans_eq ?_
  · intro u hu
    rw [Set.uIoc_of_le ht] at hu
    let y := rotor a u v
    have hy : ‖y‖ ≤ ‖v‖ := contraction (rotor_contraction _ _) _
    rw [tiltedRotor_zero,add_mul,mul_assoc _ ‖W‖]
    refine (triangle _ (rotor a (t-u) (W y)) _).trans (add_le_add ?_ ?_)
    · have h := (diff_bound e a z (sub_nonneg.mpr hu.2)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self t hu.1.le) (norm_nonneg _))
      exact ((tiltedRotor e a (t-u) z - rotor a (t-u)).le_of_opNorm_le h (W y)).trans
        (mul_le_mul_of_nonneg_left ((W.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (by positivity))
    · rw [← map_sub]
      exact (contraction (rotor_contraction _ _) _).trans
        (((W-V).le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  · rw [sub_zero,abs_of_nonneg ht]
    ring

/-- Response to a common real source in the direction e. -/
def tiltResponse (e : Point) (a t : ℝ) : Op := tiltInsert e a 0 t (tiltRate e a)

theorem tiltResponse_apply (e : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Modes) :
    tiltResponse e a t v = ∫ u in (0:ℝ)..t,
      rotor a (t-u) (tiltRate e a (rotor a u v)) := by
  rw [tiltResponse,tiltInsert_apply _ _ _ ht]
  simp only [tiltedRotor_zero]

theorem tiltedRotor_deriv (e : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (tiltedRotor e a t) (tiltResponse e a t) 0 := by
  let W := fieldSlope (tiltPotential e a)
  have hW : Tendsto W (𝓝[≠] 0) (𝓝 (tiltRate e a)) := by
    simpa only [zero_add] using! (tiltPotential_deriv e a).tendsto_slope_zero
  have hv := tendsto_iff_norm_sub_tendsto_zero.mp
    ((tiltPotential_deriv e a).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({(0:ℝ)}ᶜ))))
  rw [tiltPotential_zero] at hv
  have hb := (((hv.const_mul t).mul hW.norm).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hW)).mul_const t
  rw [mul_zero,zero_mul,add_zero,zero_mul] at hb
  have hi : Tendsto (fun z => tiltInsert e a z t (W z)) (𝓝[≠] 0) (𝓝 (tiltResponse e a t)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun z => insert_bound e a z ht (W z) (tiltRate e a)) hb)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hi.congr' (.of_forall fun z => ?_)
  apply ContinuousLinearMap.ext
  intro v
  simp only [zero_add,smul_apply,tiltedRotor_zero e a t,tiltedRotor_difference _ _ _ ht,
    tiltInsert_apply _ _ _ ht,W,fieldSlope,tiltPotential_zero,map_smul_of_tower,
    intervalIntegral.integral_smul]

end Pendulum.Spherical
