module

public import Spherical.Geo

/-!
# Invariance of the spherical law

Right Haar probability on the frame group is also left invariant, by
integrating a product of two frames in both orders. In particular, the
horizontal complex coordinate can be rotated by any unit complex number.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped RealInnerProductSpace ComplexConjugate
open MeasureTheory Real TangentFrame

private theorem rotations_eq_haar (f : Frame → ℂ) (hf : Continuous f) :
    (∫ x, f x ∂rotations Space) = ∫ x, f x ∂Measure.haarMeasure ⊤ := by
  let μ : Measure Frame := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have h : Continuous (Function.uncurry fun x y : Frame => f (x * y)) :=
    hf.comp (continuous_fst.mul continuous_snd)
  have hi := integral_integral_swap
    (h.integrable_of_hasCompactSupport (μ := (rotations Space).prod μ) (.of_compactSpace _))
  simp only [integral_mul_left_eq_self (μ := μ) f,
    integral_mul_right_eq_self (μ := rotations Space) f, integral_const, probReal_univ,
    one_smul] at hi
  exact hi.symm

theorem uniform_act (g : Frame) (f : Point → ℂ) (hf : Continuous f) :
    (∫ x, f (act g x) ∂uniform) = ∫ x, f x ∂uniform := by
  rw [uniform_integral (fun x => f (act g x)) (hf.comp (act_right g)), uniform_integral f hf]
  let F (h : Frame) := f (act h north)
  have hF : Continuous F := hf.comp (act_left _)
  change (∫ h : Frame, F (g * h) ∂rotations Space) = ∫ h, F h ∂rotations Space
  rw [rotations_eq_haar (fun h => F (g * h)) (hF.comp (continuous_const.mul continuous_id)),
    rotations_eq_haar F hF, integral_mul_left_eq_self]

def plane (v : Space) : ℂ := (v 1 : ℂ) + (v 2 : ℂ) * Complex.I

theorem plane_norm (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + ‖plane v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [plane, Real.norm_eq_abs]
  ring

@[simp] theorem plane_tangent (z : ℂ) : plane (tangent z) = z := by
  simp [plane, tangent, axis, EuclideanSpace.single, Complex.re_add_im]

theorem tangent_plane (v : Space) (hv : v 0 = 0) : tangent (plane v) = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [plane, tangent, axis, EuclideanSpace.single, PiLp.single_apply, hv]

def turnMap (u : Circle) : Space →ₗᵢ[ℝ] Space where
  toFun v := (v 0) • north.val + tangent (u * plane v)
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [north, plane, tangent, axis, EuclideanSpace.single,
      PiLp.single_apply] <;> ring
  map_smul' r v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [north, plane, tangent, axis, EuclideanSpace.single,
      PiLp.single_apply] <;> ring
  norm_map' v := by
    change ‖v 0 • north.val + tangent ((u : ℂ) * plane v)‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_left, north_tangent, norm_smul, point_norm,
      tangent_norm, norm_mul, Circle.norm_coe, Real.norm_eq_abs, mul_one, one_mul,
      sq_abs, plane_norm v]
    ring

def turnFrame (u : Circle) : Frame :=
  Unitary.linearIsometryEquiv.symm ((turnMap u).toLinearIsometryEquiv rfl)

def turn (u : Circle) (x : Point) := act (turnFrame u) x

@[fun_prop] theorem turn_continuous (u : Circle) : Continuous (turn u) := act_right _

theorem turn_val (u : Circle) (x : Point) :
    (turn u x).val = height x • north.val + tangent (u * horizontal x) := rfl

@[simp] theorem height_turn (u : Circle) (x : Point) : height (turn u x) = height x := by
  change (turn u x).val 0 = _
  rw [turn_val]
  norm_num [north, tangent, axis, EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem horizontal_turn (u : Circle) (x : Point) :
    horizontal (turn u x) = (u : ℂ) * horizontal x := by
  change plane (turn u x).val = _
  rw [turn_val]
  generalize (u : ℂ) * horizontal x = z
  simp [north, tangent, axis, EuclideanSpace.single, plane]

theorem uniform_turn (u : Circle) (f : Point → ℂ) (hf : Continuous f) :
    (∫ x, f (turn u x) ∂uniform) = ∫ x, f x ∂uniform :=
  uniform_act (turnFrame u) f hf

end Pendulum.Spherical
