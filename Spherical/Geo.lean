module

public import Spherical.MirrorL2

/-!
# The unit two-sphere and its circle of neighbours

A point is a unit vector in real Euclidean three-space. Haar measure
on orthogonal frames induces the spherical probability. Angles within
a tangent plane have normalized circle Haar measure.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped RealInnerProductSpace ComplexConjugate
open MeasureTheory Real TangentFrame

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Point := ↥(Metric.sphere (0 : Space) 1)
abbrev Frame := Orient Space

instance pointMeas : MeasurableSpace Point := borel _
instance pointBorel : BorelSpace Point := ⟨rfl⟩

theorem point_norm (x : Point) : ‖x.val‖ = 1 := by
  simp

def height (x : Point) : ℝ := x.val 0
def horizontal (x : Point) : ℂ := (x.val 1 : ℂ) + (x.val 2 : ℂ)*Complex.I

@[fun_prop] theorem height_continuous : Continuous height :=
  (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal

@[fun_prop] theorem horizontal_continuous : Continuous horizontal := by
  unfold horizontal
  have c (i : Fin 3) : Continuous (fun x : Point => x.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
  exact (c 1).ofReal.add ((c 2).ofReal.mul continuous_const)

theorem point_sq (x : Point) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.val
  rw [point_norm, Fin.sum_univ_three] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

theorem point_eq (x : Point) : (height x:ℂ)^2 + horizontal x * conj (horizontal x) = 1 := by
  rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_one]
  congr 1
  simp [height, horizontal, Complex.normSq_apply]
  linarith only [point_sq x]

theorem point_ext {x y : Point} (hz : height x = height y) (hw : horizontal x = horizontal y) :
    x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hz
  · simpa [horizontal] using congrArg Complex.re hw
  · simpa [horizontal] using congrArg Complex.im hw

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

@[simp] theorem axis_inner (i : Fin 3) (v : Space) : ⟪axis i, v⟫ = v i := by
  rw [axis, EuclideanSpace.inner_single_left, map_one, one_mul]

@[simp] theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 i

def north : Point := ⟨axis 0, by simp⟩

def tangent (w : ℂ) : Space := w.re • axis 1 + w.im • axis 2

theorem tangent_norm (w : ℂ) : ‖tangent w‖ = ‖w‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  norm_num [tangent, axis, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs]
  ring

@[simp] theorem north_tangent (w : ℂ) : ⟪north.val, tangent w⟫ = 0 := by
  change ⟪axis 0, tangent w⟫ = 0
  rw [axis_inner]
  norm_num [tangent, axis, EuclideanSpace.single, PiLp.single_apply]

@[fun_prop] theorem tangent_continuous : Continuous tangent := by unfold tangent; fun_prop

def act (g : Frame) (x : Point) : Point :=
  ⟨g.val x.val, by rw [Metric.mem_sphere, dist_zero_right, Unitary.norm_map, point_norm]⟩

@[simp] theorem act_val (g : Frame) (x : Point) : (act g x).val = g.val x.val := rfl
@[simp] theorem act_one (x : Point) : act 1 x = x := rfl
theorem act_mul (g h : Frame) (x : Point) : act (g*h) x = act g (act h x) := rfl

@[fun_prop] theorem act_continuous : Continuous (fun v : Frame × Point => act v.1 v.2) :=
  (continuous_fst.subtypeVal.clm_apply continuous_snd.subtypeVal).subtype_mk _

@[fun_prop] theorem act_left (x : Point) : Continuous (fun g : Frame => act g x) :=
  act_continuous.comp (continuous_id.prodMk continuous_const)

@[fun_prop] theorem act_right (g : Frame) : Continuous (act g) :=
  act_continuous.comp (continuous_const.prodMk continuous_id)

/-- A reflection exchanging the two given unit vectors. -/
def swapFrame (x y : Point) : Frame :=
  Unitary.linearIsometryEquiv.symm (Submodule.reflection (Submodule.span ℝ {x.val - y.val})ᗮ)

theorem swapFrame_left (x y : Point) : act (swapFrame x y) x = y :=
  Subtype.ext (Submodule.reflection_sub ((point_norm x).trans (point_norm y).symm))

theorem swapFrame_right (x y : Point) : act (swapFrame x y) y = x := by
  have h := congrArg (act (swapFrame x y)) (swapFrame_left x y)
  rw [← h]
  exact Subtype.ext (Submodule.reflection_reflection _ _)

def frame (x : Point) : Frame := swapFrame north x

theorem frame_north (x : Point) : (frame x).val north.val = x.val :=
  congrArg Subtype.val (swapFrame_left north x)

def uniform : Measure Point := (rotations Space).map fun g => act g north

instance : IsProbabilityMeasure uniform :=
  (Measure.isProbabilityMeasure_map_iff (act_left north).aemeasurable).mpr inferInstance

instance : Measure.IsOpenPosMeasure uniform := by
  have : Measure.IsOpenPosMeasure (rotations Space) :=
    continuous_inv.isOpenPosMeasure_map inv_surjective
  exact (act_left north).isOpenPosMeasure_map (fun x => ⟨frame x, swapFrame_left north x⟩)

theorem uniform_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Point → V) (hf : Continuous f) :
    (∫ x, f x ∂uniform) = ∫ g, f (act g north) ∂rotations Space :=
  integral_map (act_left north).aemeasurable hf.aestronglyMeasurable

/-- The circle at polar angle δ from the north pole. -/
def polar (δ : ℝ) (u : Circle) : Point :=
  ⟨cos δ • north.val + sin δ • tangent u, by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, north_tangent,
      norm_smul, norm_smul, point_norm, tangent_norm, Circle.norm_coe, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    linarith [sin_sq_add_cos_sq δ]⟩

@[fun_prop] theorem polar_continuous (δ : ℝ) : Continuous (polar δ) := by
  unfold polar
  apply Continuous.subtype_mk
  fun_prop

def neighbor (x : Point) (δ : ℝ) (u : Circle) : Point := act (frame x) (polar δ u)

theorem neighbor_val (x : Point) (δ : ℝ) (u : Circle) :
    (neighbor x δ u).val = cos δ • x.val + sin δ • (frame x).val (tangent u) := by
  change (frame x).val (cos δ • north.val + sin δ • tangent u) = _
  rw [map_add, map_smul, map_smul, frame_north]

theorem neighbor_inner (x : Point) (δ : ℝ) (u : Circle) :
    ⟪x.val, (neighbor x δ u).val⟫ = cos δ := by
  conv_lhs => lhs; rw [← frame_north x]
  rw [neighbor, act_val, Unitary.inner_map_map]
  change ⟪north.val, cos δ • north.val + sin δ • tangent u⟫ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, north_tangent,
    real_inner_self_eq_norm_sq, point_norm]
  ring

@[fun_prop] theorem neighbor_continuous (x : Point) (δ : ℝ) : Continuous (neighbor x δ) :=
  (act_right _).comp (polar_continuous δ)

def avgFun (δ : ℝ) (f : Point → ℂ) (x : Point) := ∫ u, f (neighbor x δ u) ∂direction

end Pendulum.Spherical
