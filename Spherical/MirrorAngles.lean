module

public import Spherical.Mirror
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# Mirror symmetry with two independent uniform directions

The two independent angles are unit complex numbers u and w. In the
tangent frame at x the first tangent is u. The tangent at y is obtained
using the frame whose first axis continues the incoming great circle.
In particular, w = −1 means a return. Writing the rotation of u as
a rational expression avoids taking arguments even at the return.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

open scoped RealInnerProductSpace ComplexConjugate
open MeasureTheory Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two orthonormal tangent directions at a unit vector. For a sphere in
three dimensions the image of the isometry is the entire tangent plane. -/
structure TangentFrame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  x : E
  unit : ‖x‖ = 1
  D : ℂ →ₗᵢ[ℝ] E
  tangent : ∀ w, ⟪x, D w⟫ = 0

namespace TangentFrame

variable (F : TangentFrame E) (δ : ℝ) (u w : Circle)

/-- The dot product of the first and last points. -/
def radial : ℝ := cos δ ^ 2 - sin δ ^ 2 * (w : ℂ).re

/-- Tangential displacement in coordinates aligned with the first tangent,
after dividing by sin δ. -/
def planar : ℂ := ⟨cos δ * (1 + (w : ℂ).re), (w : ℂ).im⟩

def mid : E := cos δ • F.x + sin δ • F.D u

def arrival : E :=
  radial δ w • F.x + sin δ • F.D ((u : ℂ) * planar δ w)

theorem radial_sub : 1 - radial δ w = sin δ ^ 2 * (1 + (w : ℂ).re) := by
  unfold radial
  linarith [sin_sq_add_cos_sq δ]

theorem radial_nonneg (hd : 0 ≤ δ) (hp : δ ≤ π / 4) : 0 ≤ radial δ w := by
  have huw := Complex.re_le_norm (w : ℂ)
  rw [Circle.norm_coe] at huw
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * δ)
    (by linarith [pi_pos]) (by linarith)
  rw [cos_two_mul'] at hc
  unfold radial
  nlinarith [mul_le_mul_of_nonneg_left huw (sq_nonneg (sin δ))]

theorem planar_norm :
    ‖planar δ w‖ ^ 2 = (1 + (w : ℂ).re) * (1 + radial δ w) := by
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hw
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold planar radial
  dsimp
  linear_combination hw + ((w : ℂ).re * (1 + (w : ℂ).re)) * sin_sq_add_cos_sq δ

private theorem combine_norm (a b : ℝ) (v : ℂ) :
    ‖a • F.x + b • F.D v‖ ^ 2 = a ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, F.tangent,
    norm_smul, norm_smul, F.unit, F.D.norm_map, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private theorem angle_inner :
    ⟪F.D u, F.D ((u : ℂ) * planar δ w)⟫ = cos δ * (1 + (w : ℂ).re) := by
  have hn := norm_sub_sq_real (F.D u) (F.D ((u : ℂ) * planar δ w))
  rw [← map_sub, show (u : ℂ) - (u : ℂ) * planar δ w =
    (u : ℂ) * (1 - planar δ w) by ring,
    F.D.norm_map, F.D.norm_map, F.D.norm_map, norm_mul, norm_mul, Circle.norm_coe, one_mul,
    one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, one_mul,
    Complex.conj_re, Complex.normSq_eq_norm_sq] at hn
  change _ = (planar δ w).re
  linarith

theorem arrival_inner : ⟪F.x, F.arrival δ u w⟫ = radial δ w := by
  rw [arrival, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.tangent,
    real_inner_self_eq_norm_sq, F.unit]
  ring

theorem is_path : TwoStep δ F.x (F.mid δ u) (F.arrival δ u w) := by
  refine ⟨F.unit, ?_, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [mid, F.combine_norm, Circle.norm_coe]
    linarith [sin_sq_add_cos_sq δ]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [arrival, F.combine_norm, norm_mul, Circle.norm_coe, one_mul, planar_norm,
      ← mul_assoc, ← radial_sub]
    ring
  · rw [mid, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, F.unit, F.tangent]
    ring
  · rw [mid, inner_add_left, real_inner_smul_left, F.arrival_inner, real_inner_smul_left,
      arrival, inner_add_right, real_inner_smul_right, real_inner_comm F.x, F.tangent,
      real_inner_smul_right, F.angle_inner]
    linear_combination -cos δ * radial_sub δ w

/-- The rotation of the first tangent after reflection, in complex coordinates.
The formula stays regular even if the endpoints coincide. -/
def spin : ℂ := ((2 * cos δ / (1 + radial δ w) : ℝ) : ℂ) * planar δ w - 1

theorem spin_planar (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    spin δ w * conj (planar δ w) = planar δ w := by
  have hr : 0 < 1 + radial δ w := by linarith [radial_nonneg δ w hd hp]
  rw [spin, sub_mul, one_mul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.normSq_eq_norm_sq, planar_norm, sub_eq_iff_eq_add, Complex.add_conj]
  apply congrArg Complex.ofReal
  change _ = 2 * (cos δ * (1 + (w:ℂ).re))
  field_simp

theorem spin_norm (hd : 0 ≤ δ) (hp : δ ≤ π / 4) : ‖spin δ w‖ = 1 := by
  have ht : spin δ w * conj (spin δ w) = 1 := by
    have eq : conj (spin δ w) =
        (2 * cos δ / (1 + radial δ w) : ℝ) * conj (planar δ w) - 1 := by
      rw [spin, map_sub, map_mul, Complex.conj_ofReal, map_one]
    rw [eq, mul_sub, mul_one, mul_comm _ (conj _), ← mul_assoc, spin_planar δ w hd hp,
      mul_comm, spin]
    ring
  rw [Complex.mul_conj, ← Complex.ofReal_one] at ht
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_injective ht, one_pow]

def rotateDir (hd : 0 ≤ δ) (hp : δ ≤ π / 4) : Circle :=
  ⟨spin δ w, mem_sphere_zero_iff_norm.mpr (spin_norm δ w hd hp)⟩

theorem arrival_mirror (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    F.arrival δ (u * rotateDir δ w hd hp) w⁻¹ = F.arrival δ u w := by
  have h₁ : radial δ w⁻¹ = radial δ w := by
    rw [radial, radial, Circle.coe_inv_eq_conj, Complex.conj_re]
  have h₂ : planar δ w⁻¹ = conj (planar δ w) := by
    unfold planar
    rw [Circle.coe_inv_eq_conj]
    rfl
  rw [arrival, arrival, h₁, h₂, Circle.coe_mul, mul_assoc]
  change _ + sin δ • F.D ((u : ℂ) * (spin δ w * conj (planar δ w))) = _
  rw [spin_planar δ w hd hp]

theorem mid_mirror (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    F.mid δ (u * rotateDir δ w hd hp) =
      reflectMid δ F.x (F.mid δ u) (F.arrival δ u w) := by
  let k := 2 * cos δ / (1 + radial δ w)
  have hr : 0 < 1 + radial δ w := by linarith [radial_nonneg δ w hd hp]
  have hk : k * (1 + radial δ w) = 2 * cos δ := div_mul_cancel₀ _ hr.ne'
  have he : (u : ℂ) * (rotateDir δ w hd hp : ℂ) = k • ((u : ℂ) * planar δ w) - (u : ℂ) := by
    change (u : ℂ) * (k * planar δ w - 1) = _
    rw [Complex.real_smul]
    ring
  rw [reflectMid, F.arrival_inner, mid, Circle.coe_mul, he, map_sub, map_smul, mid, arrival]
  change _ = k • _ - _
  rw [← add_assoc F.x, show F.x + radial δ w • F.x = (1 + radial δ w) • F.x by
    rw [add_smul, one_smul], smul_add, smul_smul, hk]
  module

/-- Normalized uniform measure on either angular variable. -/
def direction : Measure Circle := Measure.haarMeasure ⊤
deriving Measure.IsHaarMeasure

instance : IsProbabilityMeasure direction := ⟨Measure.haarMeasure_self⟩

/-- Joint law of the independent turning and initial angles, in that order. -/
def angles : Measure (Circle × Circle) := direction.prod direction
deriving IsProbabilityMeasure

theorem mid_cont : Continuous (fun t : Circle × Circle => F.mid δ t.2) := by
  unfold mid
  exact continuous_const.add (continuous_const.smul (F.D.continuous.comp
    (continuous_subtypeVal.comp continuous_snd)))

theorem planar_cont : Continuous (planar δ) := by
  have hc : Continuous (fun w : Circle => (w:ℂ)) := continuous_subtypeVal
  have h : planar δ = fun w : Circle =>
      ((cos δ * (1 + (w : ℂ).re) : ℝ) : ℂ) + ((w : ℂ).im : ℂ) * Complex.I := by
    funext w
    exact (Complex.re_add_im (planar δ w)).symm
  rw [h]
  fun_prop

theorem arrival_cont : Continuous (fun t : Circle × Circle => F.arrival δ t.2 t.1) := by
  have hc : Continuous (fun w : Circle => (w:ℂ)) := continuous_subtypeVal
  have hr : Continuous (radial δ) := by unfold radial; fun_prop
  have hp := planar_cont δ
  unfold arrival
  fun_prop

theorem reflected_cont (hd : 0 ≤ δ) (hp : δ ≤ π / 4) :
    Continuous (fun t : Circle × Circle =>
      reflectMid δ F.x (F.mid δ t.2) (F.arrival δ t.2 t.1)) := by
  have ha := F.arrival_cont δ
  have hm := F.mid_cont δ
  have hr : Continuous (radial δ) := by
    have hc : Continuous (fun w : Circle => (w:ℂ)) := continuous_subtypeVal
    unfold radial
    fun_prop
  unfold reflectMid
  simp_rw [F.arrival_inner]
  refine Continuous.sub (Continuous.smul (continuous_const.div (by fun_prop) ?_) (by fun_prop)) hm
  intro t
  exact ne_of_gt (by linarith [radial_nonneg δ t.1 hd hp])

/-- Equal laws of the two paths with common endpoints, tested against a
continuous function of the middle and final vertices. -/
theorem mirror_integral (hd : 0 ≤ δ) (hp : δ ≤ π / 4)
    (f : E → E → ℂ) (hf : Continuous (Function.uncurry f)) :
    (∫ t, f (reflectMid δ F.x (F.mid δ t.2) (F.arrival δ t.2 t.1))
      (F.arrival δ t.2 t.1) ∂angles) =
    ∫ t, f (F.mid δ t.2) (F.arrival δ t.2 t.1) ∂angles := by
  have h1 := hf.comp ((F.reflected_cont δ hd hp).prodMk (F.arrival_cont δ))
  have h2 := hf.comp ((F.mid_cont δ).prodMk (F.arrival_cont δ))
  simp only [Function.comp_def, Function.uncurry] at h1 h2
  unfold angles
  rw [integral_prod _ (h1.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_prod _ (h2.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [← integral_inv_eq_self
    (fun w => ∫ u, f (F.mid δ u) (F.arrival δ u w) ∂direction) direction]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_mul_right_eq_self (μ := direction)
    (fun u => f (F.mid δ u) (F.arrival δ u w⁻¹)) (rotateDir δ w hd hp)]
  simp only [F.arrival_mirror, F.mid_mirror]

/-- The gauged two-step walk on the tangent frame, with independent
uniform choices of initial tangent and turn. -/
def weighted (b : ℝ) (e : E) (ψ : E → ℂ) : ℂ :=
  ∫ t, pathPhase b e F.x (F.mid δ t.2) (F.arrival δ t.2 t.1) *
    ψ (F.arrival δ t.2 t.1) ∂angles

/-- The free two-step walk. -/
def free {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : E → V) : V :=
  ∫ t, ψ (F.arrival δ t.2 t.1) ∂angles

/-- The pointwise comparison (S38.22) with the actual angular expectations. -/
theorem weighted_sub_free (hd : 0 ≤ δ) (hp : δ ≤ π / 4)
    (b : ℝ) {e : E} (he : ‖e‖ = 1) {ψ : E → ℂ} (hψ : Continuous ψ) :
    ‖F.weighted δ b e ψ - F.free δ ψ‖ ≤
      comparisonCoeff b δ * F.free δ (fun z => ‖ψ z‖) := by
  let f := fun y z => pathPhase b e F.x y z * ψ z
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry pathPhase
    fun_prop
  let A := fun t : Circle × Circle => f (F.mid δ t.2) (F.arrival δ t.2 t.1)
  let B := fun t : Circle × Circle => f
    (reflectMid δ F.x (F.mid δ t.2) (F.arrival δ t.2 t.1)) (F.arrival δ t.2 t.1)
  let V := fun t : Circle × Circle => ψ (F.arrival δ t.2 t.1)
  have hA : Continuous A := hf.comp ((F.mid_cont δ).prodMk (F.arrival_cont δ))
  have hB : Continuous B := hf.comp ((F.reflected_cont δ hd hp).prodMk (F.arrival_cont δ))
  have hV : Continuous V := hψ.comp (F.arrival_cont δ)
  have hmean : F.weighted δ b e ψ = ∫ t, (A t + B t) / 2 ∂angles := by
    rw [integral_div, integral_add (hA.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hB.integrable_of_hasCompactSupport (.of_compactSpace _)),
      show (∫ t, B t ∂angles) = ∫ t, A t ∂angles from F.mirror_integral δ hd hp f hf]
    change (∫ t, A t ∂angles) = _
    ring
  have hsum : Continuous fun t => (A t + B t) / 2 := by fun_prop
  change ‖F.weighted δ b e ψ - ∫ t, V t ∂angles‖ ≤ comparisonCoeff b δ * ∫ t, ‖V t‖ ∂angles
  rw [hmean, ← integral_sub (hsum.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hV.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((hV.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
  filter_upwards with t
  have h := (F.is_path δ t.2 t.1).phase_bound hd hp he b
  unfold A B f V
  rw [← add_mul, mul_div_right_comm, ← sub_one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end TangentFrame
end Pendulum.Spherical
