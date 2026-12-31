module

public import Spherical.GeoTurn

/-!
# The spherical circle average

An orthogonal frame taking the pole to a given point parametrizes its
circle of neighbours. Two such frames differ by a rotation or reflection
of the parameter circle. This proves frame independence and allows the
continuous average to descend from the compact frame group to the sphere.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped RealInnerProductSpace ComplexConjugate
open MeasureTheory Real TangentFrame

@[simp] theorem height_polar (δ : ℝ) (u : Circle) :
    height (polar δ u) = cos δ := by
  norm_num [height, polar, north, tangent, axis, EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem horizontal_polar (δ : ℝ) (u : Circle) :
    horizontal (polar δ u) = sin δ * (u : ℂ) := by
  norm_num [horizontal, polar, north, tangent, axis, EuclideanSpace.single, PiLp.single_apply]
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

theorem height_horizontal_sq (x : Point) : height x ^ 2 + ‖horizontal x‖ ^ 2 = 1 := by
  change x.val 0 ^ 2 + ‖plane x.val‖ ^ 2 = 1
  rw [← plane_norm, point_norm, one_pow]

theorem height_bounds (x : Point) : -1 ≤ height x ∧ height x ≤ 1 := by
  constructor <;> nlinarith [height_horizontal_sq x, sq_nonneg ‖horizontal x‖]

theorem exists_polar (x : Point) : ∃ δ : ℝ, ∃ u : Circle, x = polar δ u := by
  have h : 1 - height x ^ 2 = ‖horizontal x‖ ^ 2 := by linarith [height_horizontal_sq x]
  have hu : ∃ u : Circle, horizontal x = (‖horizontal x‖ : ℂ) * u := by
    by_cases hz : horizontal x = 0
    · exact ⟨1, by simp [hz]⟩
    · have hn := norm_ne_zero_iff.mpr hz
      refine ⟨⟨horizontal x / ‖horizontal x‖, ?_⟩, (mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr hn)).symm⟩
      change horizontal x / ‖horizontal x‖ ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hn]
  obtain ⟨u, hu⟩ := hu
  refine ⟨arccos (height x), u, point_ext ?_ ?_⟩
  · rw [height_polar, cos_arccos (height_bounds x).1 (height_bounds x).2]
  · rw [horizontal_polar, sin_arccos, h, sqrt_sq (norm_nonneg _)]
    exact hu

theorem turn_north (c : Circle) : turn c north = north := by
  apply point_ext (height_turn _ _)
  rw [horizontal_turn]
  norm_num [horizontal, north, axis, EuclideanSpace.single, PiLp.single_apply]

theorem turn_polar (c : Circle) (δ : ℝ) (u : Circle) :
    turn c (polar δ u) = polar δ (c*u) := by
  apply point_ext
  · simp
  · simp only [horizontal_turn, horizontal_polar, Circle.coe_mul]
    ring

private def east : Point := ⟨axis 1, by simp⟩

private theorem fixed_axis {k : Frame} {i : Fin 3} (h : k.val (axis i) = axis i)
    (v : Space) : (k.val v) i = v i := by
  rw [← axis_inner, ← h, Unitary.inner_map_map, axis_inner]

private theorem fix_two {k : Frame} (hn : act k north = north) (he : act k east = east) :
    k.val (axis 2) = axis 2 ∨ k.val (axis 2) = -axis 2 := by
  let v : Point := ⟨k.val (axis 2), by simp [Unitary.norm_map]⟩
  have h0 : v.val 0 = 0 := by
    rw [show v.val = k.val (axis 2) from rfl,
      fixed_axis (k := k) (i := 0) (congrArg Subtype.val hn)]
    norm_num [axis, EuclideanSpace.single, PiLp.single_apply]
  have h1 : v.val 1 = 0 := by
    rw [show v.val = k.val (axis 2) from rfl,
      fixed_axis (k := k) (i := 1) (congrArg Subtype.val he)]
    norm_num [axis, EuclideanSpace.single, PiLp.single_apply]
  have h2 : v.val 2 ^ 2 = 1 := by simpa [h0, h1] using point_sq v
  change v.val = axis 2 ∨ v.val = -axis 2
  rcases sq_eq_one_iff.mp h2 with ht | ht
  · left
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [axis, EuclideanSpace.single, PiLp.single_apply, h0, h1, ht]
  · right
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [axis, EuclideanSpace.single, PiLp.single_apply, h0, h1, ht]

private theorem stabilizer_decomp {h : Frame} (hn : act h north = north) :
    ∃ c : Circle, ∃ k : Frame, act k north = north ∧ act k east = east ∧
      h = turnFrame c * k := by
  have h0 : (act h east).val 0 = 0 := by
    rw [act_val, fixed_axis (k := h) (i := 0) (congrArg Subtype.val hn)]
    norm_num [east, axis, EuclideanSpace.single, PiLp.single_apply]
  have hu : ‖horizontal (act h east)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖plane (act h east).val‖ ^ 2 = _
    simpa only [point_norm, h0, zero_pow (by decide : 2 ≠ 0), zero_add] using (plane_norm (act h east).val).symm
  let c : Circle := ⟨horizontal (act h east), by
    change horizontal (act h east) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, hu]⟩
  have he : act h east = turn c east := by
    apply point_ext
    · rw [height_turn]
      change (act h east).val 0 = _
      rw [h0]
      norm_num [height, east, axis, EuclideanSpace.single, PiLp.single_apply]
    · rw [horizontal_turn, show horizontal east = 1 by
        norm_num [horizontal, east, axis, EuclideanSpace.single, PiLp.single_apply], mul_one]
  refine ⟨c, (turnFrame c)⁻¹ * h, ?_, ?_, (mul_inv_cancel_left _ _).symm⟩
  · rw [act_mul, hn]
    conv_lhs => arg 2; rw [← turn_north c]
    rw [turn, ← act_mul, inv_mul_cancel, act_one]
  · rw [act_mul, he, turn, ← act_mul, inv_mul_cancel, act_one]

private theorem fixed_integral {k : Frame} (hn : act k north = north)
    (he : act k east = east) (δ : ℝ) (f : Point → ℂ) :
    (∫ u, f (act k (polar δ u)) ∂direction) = ∫ u, f (polar δ u) ∂direction := by
  have hn' : k.val north.val = north.val := congrArg Subtype.val hn
  have he' : k.val (axis 1) = axis 1 := congrArg Subtype.val he
  rcases fix_two hn he with hk | hk
  · apply integral_congr_ae
    filter_upwards with u
    apply congrArg f
    apply Subtype.ext
    simp only [act_val, polar, tangent, map_add, map_smul, hn', he', hk]
  · rw [← integral_inv_eq_self (fun u => f (polar δ u)) direction]
    apply integral_congr_ae
    filter_upwards with u
    apply congrArg f
    apply Subtype.ext
    simp only [act_val, polar, tangent, map_add, map_smul, hn', he', hk,
      Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

theorem stabilizer_integral {h : Frame} (hn : act h north = north) (δ : ℝ)
    (f : Point → ℂ) :
    (∫ u, f (act h (polar δ u)) ∂direction) = ∫ u, f (polar δ u) ∂direction := by
  obtain ⟨c, k, hkn, hke, rfl⟩ := stabilizer_decomp hn
  change (∫ u, f (turn c (act k (polar δ u))) ∂direction) = _
  rw [fixed_integral hkn hke δ (fun x => f (turn c x))]
  simp_rw [turn_polar]
  exact integral_mul_left_eq_self (fun u => f (polar δ u)) c

/-- Any frame with the prescribed centre gives the same circle integral. -/
theorem avgFun_frame (δ : ℝ) (f : Point → ℂ) (g : Frame) :
    avgFun δ f (act g north) = ∫ u, f (act g (polar δ u)) ∂direction := by
  let h := g⁻¹ * frame (act g north)
  have hn : act h north = north := by
    rw [show h = g⁻¹ * frame (act g north) from rfl, act_mul, frame, swapFrame_left,
      ← act_mul, inv_mul_cancel, act_one]
  have he : frame (act g north) = g * h := (mul_inv_cancel_left _ _).symm
  unfold avgFun neighbor
  rw [he]
  exact stabilizer_integral hn δ (fun x => f (act g x))

theorem avgFun_act (δ : ℝ) (f : Point → ℂ) (g : Frame) (x : Point) :
    avgFun δ f (act g x) = ∫ u, f (act g (neighbor x δ u)) ∂direction := by
  have h := avgFun_frame δ f (g * frame x)
  rw [act_mul, frame, swapFrame_left] at h
  exact h

@[fun_prop] theorem act_polar_continuous (δ : ℝ) :
    Continuous (fun v : Frame × Circle => act v.1 (polar δ v.2)) :=
  act_continuous.comp (continuous_fst.prodMk ((polar_continuous δ).comp continuous_snd))

theorem avgFun_continuous (δ : ℝ) {f : Point → ℂ} (hf : Continuous f) :
    Continuous (avgFun δ f) := by
  have hq := (act_left north).isClosedMap.isQuotientMap (act_left north)
    (fun x => ⟨frame x, swapFrame_left north x⟩)
  rw [hq.continuous_iff]
  simp only [Function.comp_def, avgFun_frame]
  have hc : Continuous (Function.uncurry fun g u => f (act g (polar δ u))) :=
    hf.comp (act_polar_continuous δ)
  have ht := continuous_parametric_integral_of_continuous (μ := direction) hc isCompact_univ
  rw [Measure.restrict_univ] at ht
  exact ht

/-- Spherical averaging with normalized angular measure, on continuous functions. -/
def average (δ : ℝ) (f : C(Point, ℂ)) : C(Point, ℂ) :=
  ⟨avgFun δ f, avgFun_continuous δ f.continuous⟩

theorem average_apply (δ : ℝ) (f : C(Point, ℂ)) (x : Point) :
    average δ f x = ∫ u, f (neighbor x δ u) ∂direction := rfl

theorem average_frame (δ : ℝ) (f : C(Point, ℂ)) (g : Frame) :
    average δ f (act g north) = ∫ u, f (act g (polar δ u)) ∂direction :=
  avgFun_frame δ f g

theorem average_act (δ : ℝ) (f : C(Point, ℂ)) (g : Frame) (x : Point) :
    average δ f (act g x) = ∫ u, f (act g (neighbor x δ u)) ∂direction :=
  avgFun_act δ f g x

end Pendulum.Spherical
