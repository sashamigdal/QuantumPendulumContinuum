module

public import Spherical.GeoAverage

/-!
# Two spherical steps in a single tangent frame

For the second step choose the frame continuing the first great circle.
Its azimuth is then the turning variable in the mirror argument. Frame
independence of the circle integral gives the original spherical average.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.SharpPair
open scoped RealInnerProductSpace
open MeasureTheory Real TangentFrame

def tangentMap : ℂ →ₗᵢ[ℝ] Space where
  toFun := tangent
  map_add' u v := by simp only [tangent, Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' a u := by simp [tangent, smul_add, smul_smul]
  norm_map' := tangent_norm

/-- The same frame used to define the spherical neighbour at x. -/
def chart (x : Point) : TangentFrame Space where
  x := x.val
  unit := point_norm x
  D := ((Unitary.linearIsometryEquiv (frame x)).toLinearIsometry).comp tangentMap
  tangent w := by
    change ⟪x.val, (frame x).val (tangent w)⟫ = 0
    rw [← frame_north x, Unitary.inner_map_map, north_tangent]

theorem chart_mid (x : Point) (δ : ℝ) (u : Circle) :
    (chart x).mid δ u = (neighbor x δ u).val := (neighbor_val x δ u).symm

/-- Rotation through δ in the plane of the first two coordinates. -/
private def swingMap (δ : ℝ) : Space →ₗᵢ[ℝ] Space where
  toFun v := (cos δ * v 0 - sin δ * v 1) • axis 0 +
    (sin δ * v 0 + cos δ * v 1) • axis 1 + v 2 • axis 2
  map_add' v w := by
    simp only [PiLp.add_apply, mul_add]
    module
  map_smul' a v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    norm_num [axis, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq δ

private def swing (δ : ℝ) : Frame :=
  Unitary.linearIsometryEquiv.symm ((swingMap δ).toLinearIsometryEquiv rfl)

private theorem swing_north (δ : ℝ) : act (swing δ) north = polar δ 1 := by
  apply Subtype.ext
  change swingMap δ north.val = _
  simp [swingMap, north, polar, tangent, axis, EuclideanSpace.single]

private theorem swing_height (δ : ℝ) (w : Circle) :
    height (act (swing δ) (polar δ w)) = radial δ w := by
  change swingMap δ (polar δ w).val 0 = _
  norm_num [swingMap, polar, north, tangent, axis, EuclideanSpace.single, PiLp.single_apply, radial]
  ring

private theorem swing_horizontal (δ : ℝ) (w : Circle) :
    horizontal (act (swing δ) (polar δ w)) = sin δ • planar δ w := by
  change plane (swingMap δ (polar δ w).val) = _
  apply Complex.ext <;> norm_num [plane, swingMap, polar, north, tangent, axis, EuclideanSpace.single,
    PiLp.single_apply, planar, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  ring

/-- Final point with independent initial direction u and turning angle w. -/
def endpoint (x : Point) (δ : ℝ) (u w : Circle) : Point :=
  ⟨(chart x).arrival δ u w, mem_sphere_zero_iff_norm.mpr ((chart x).is_path δ u w).last⟩

theorem endpoint_cont (x : Point) (δ : ℝ) :
    Continuous (fun t : Circle × Circle => endpoint x δ t.2 t.1) :=
  ((chart x).arrival_cont δ).subtype_mk _

private theorem endpoint_eq (x : Point) (δ : ℝ) (u w : Circle) :
    endpoint x δ u w = act (frame x * turnFrame u * swing δ) (polar δ w) := by
  apply Subtype.ext
  rw [act_mul, act_mul]
  change (chart x).arrival δ u w = (frame x).val (turn u (act (swing δ) (polar δ w))).val
  rw [turn_val, swing_height, swing_horizontal, mul_smul_comm, map_add, map_smul, frame_north]
  change _ = _ + (frame x).val (tangentMap _)
  rw [map_smul, map_smul]
  rfl

theorem endpoint_avg (x : Point) (δ : ℝ) (u : Circle) (f : C(Point,ℂ)) :
    average δ f (neighbor x δ u) = ∫ w, f (endpoint x δ u w) ∂direction := by
  have h : neighbor x δ u = act (frame x * turnFrame u * swing δ) north := by
    rw [act_mul, swing_north, act_mul]
    change _ = act (frame x) (turn u (polar δ 1))
    rw [turn_polar, mul_one]
    rfl
  simp only [h, average_frame, endpoint_eq]

end Pendulum.Spherical.SharpPair
