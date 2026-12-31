module

public import Spherical.SmallAngles

/-!
# Oscillatory phases on the sphere

A reflection whose normal is (t,1,0) perturbs the polar height by a
quantity of order t, with linear term −2 t x₁. At t = 1/b this gives
a fixed transverse phase. The measure of its exceptional great circle
is zero by rotation invariance.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

private theorem generic_sum (f g : Point → ℝ) (hf : Measurable f) (hg : Measurable g) :
    ∃ t : ℝ, ∀ᵐ x ∂uniform, f x + t*g x = 0 → f x = 0 ∧ g x = 0 := by
  have h := Measure.countable_meas_level_set_pos (μ := uniform) ((hf.neg).div hg)
  have he := h.measure_zero volume
  obtain ⟨t,ht⟩ := Set.nonempty_compl.mpr (show {t | 0 < uniform {x | (-f / g) x = t}} ≠ univ by intro hh; rw [hh] at he; simp at he)
  have hn : uniform {x | -f x/g x = t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
  refine ⟨t,?_⟩
  filter_upwards [show ∀ᵐ x ∂uniform, -f x/g x ≠ t from by simpa only [ae_iff, not_not] using hn] with x hx he
  by_cases hy : g x = 0
  · exact ⟨by simpa [hy] using he, hy⟩
  · exact False.elim (hx ((div_eq_iff hy).mpr (by linarith)))

private theorem equator_null : ∀ᵐ x ∂uniform, (x.val 1 : ℝ) ≠ 0 := by
  have h (i : Fin 3) : Measurable (fun x : Point => x.val i) :=
    ((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal).measurable
  obtain ⟨r,hr⟩ := generic_sum _ _ (h 0) (h 1)
  obtain ⟨s,hs⟩ := generic_sum _ _ ((h 0).add ((measurable_const (a := r)).mul (h 1))) (h 2)
  let v := axis 0 + r • axis 1 + s • axis 2
  have hv : v ≠ 0 := by
    intro hz
    have h' := congrArg (fun w : Space => w 0) hz
    simp [v,axis,EuclideanSpace.single] at h'
  let e : Point := ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hn : ∀ᵐ x ∂uniform, height (act (frame e) x) ≠ 0 := by
    filter_upwards [hr,hs] with x hx hy
    simp only [height_frame,e,v,real_inner_smul_left,inner_add_left,axis_inner]
    intro he
    obtain ⟨h₁,h₂⟩ := hy ((mul_eq_zero.mp he).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
    obtain ⟨h₃,h₄⟩ := hx h₁
    have h' := point_sq x
    rw [h₂,h₃,h₄] at h'
    norm_num at h'
  have hh : ∀ᵐ x ∂uniform, height x ≠ 0 := by
    rw [← (act_preserving (frame e)).map_eq]
    exact (ae_map_iff (act_right _).measurable.aemeasurable
      (measurableSet_eq_fun height_continuous.measurable measurable_const).compl).mpr hn
  have he := (act_preserving (frame (⟨axis 1,by simp⟩ : Point))).quasiMeasurePreserving.ae hh
  simpa only [height_frame,axis_inner] using he

private def shiftFrame (t : ℝ) : Frame :=
  Unitary.linearIsometryEquiv.symm
    (Submodule.reflection (Submodule.span ℝ {t • axis 0 + axis 1})ᗮ)

private theorem shift_height (t : ℝ) (x : Point) :
    height (act (shiftFrame t) x) = height x -
      2*t*((t * height x + x.val 1)/(1+t^2)) := by
  have h : ‖t • axis 0 + axis 1‖^2 = 1+t^2 := by
    rw [norm_add_sq_real, norm_smul, axis_norm, axis_norm, real_inner_smul_left, axis_inner]
    simp [axis,EuclideanSpace.single,Real.norm_eq_abs]
    ring
  change ((Submodule.span ℝ {t • axis 0 + axis 1})ᗮ.reflection x.val) 0 = _
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq,h,inner_add_left,real_inner_smul_left,axis_inner,
    two_smul]
  simp [axis,EuclideanSpace.single,height]
  ring

private theorem shift_cont (x : Point) :
    Continuous (fun t => act (shiftFrame t) x) := by
  let v := fun t : ℝ => t • axis 0 + axis 1
  have hn (t : ℝ) : v t ≠ 0 := by
    intro h
    have h' := congrArg (fun w : Space => w 1) h
    simp [v,axis,EuclideanSpace.single] at h'
  apply continuous_induced_rng.mpr
  change Continuous (fun t => (Submodule.span ℝ {v t})ᗮ.reflection x.val)
  simp only [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id,id_eq,two_smul]
  have hv : Continuous v := by unfold v; fun_prop
  have hz := ((hv.inner (continuous_const (y := x.val))).div (hv.norm.pow 2)
    (fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t)))).smul hv
  exact ((hz.add hz).sub continuous_const).neg


private def transverse (t : ℝ) (x : Point) :=
  Complex.exp (Complex.ofReal (-2 * ((t * height x + x.val 1)/(1+t^2))) * Complex.I)

private theorem transverse_norm (t : ℝ) (x : Point) : ‖transverse t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem transverse_cont (t : ℝ) : Continuous (transverse t) := by
  have h : Continuous (fun x : Point => x.val 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_subtypeVal
  unfold transverse
  fun_prop

private theorem transverse_ae : ∀ᵐ x ∂uniform, transverse 0 x ≠ 1 := by
  filter_upwards [equator_null] with x hx
  have h : |-2*x.val 1| ≤ Real.pi := by
    have he := point_sq x
    have hh : |x.val 1| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.two_le_pi]
  intro he
  have hr := congrArg Complex.re he
  simp only [transverse,zero_mul,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,div_one,Complex.exp_ofReal_mul_I_re,Complex.one_re] at hr
  have hp : 0 < 2 / Real.pi^2 * (-2*x.val 1)^2 := by positivity
  linarith [Real.cos_le_one_sub_mul_cos_sq h]

private def shifted (t : ℝ) (x : Point) := act (shiftFrame 0) (act (shiftFrame t) x)

private theorem phase_shift {b : ℝ} (hb : b ≠ 0) (x : Point) :
    phaseFun (2*b) (shifted b⁻¹ x) = transverse b⁻¹ x * phaseFun (2*b) x := by
  rw [phaseFun_apply,phaseFun_apply,shifted,shift_height,shift_height,transverse,
    ← Complex.exp_add]
  congr 1
  unfold scale
  push_cast
  field_simp
  ring

private def shiftError (F G : C(Point,ℂ)) (t : ℝ) (x : Point) :=
  F x - (G x - G (shifted t x) * transverse t x)

private theorem error_cont (F G : C(Point,ℂ)) (t : ℝ) : Continuous (shiftError F G t) :=
  F.continuous.sub (G.continuous.sub
    ((G.continuous.comp ((act_right _).comp (act_right _))).mul (transverse_cont _)))

private theorem shift_bound (F G : C(Point,ℂ)) {b : ℝ} (hb : b ≠ 0) :
    ‖∫ x, F x * phaseFun (2*b) x ∂uniform‖ ≤ ∫ x, ‖shiftError F G b⁻¹ x‖ ∂uniform := by
  have hu : (∫ x, shiftError F G b⁻¹ x * phaseFun (2*b) x ∂uniform) =
      ∫ x, F x * phaseFun (2*b) x ∂uniform := by
    have h (H : C(Point,ℂ)) := (H.continuous.mul (phaseFun (2*b)).continuous)
    have hi := (h G).comp ((act_right (shiftFrame 0)).comp (act_right (shiftFrame b⁻¹)))
    have he : (∫ x, G (shifted b⁻¹ x) * phaseFun (2*b) (shifted b⁻¹ x) ∂uniform) =
        ∫ x, G x * phaseFun (2*b) x ∂uniform := by
      exact (uniform_act (shiftFrame b⁻¹) _ ((h G).comp (act_right (shiftFrame 0)))).trans
        (uniform_act (shiftFrame 0) _ (h G))
    have h₁ := ((h G).sub hi).integrable_of_hasCompactSupport (μ := uniform) (.of_compactSpace _)
    simp only [shiftError,sub_mul,mul_assoc,← phase_shift hb]
    erw [integral_sub ((h F).integrable_of_hasCompactSupport (.of_compactSpace _)) h₁,
      integral_sub ((h G).integrable_of_hasCompactSupport (.of_compactSpace _))
        (hi.integrable_of_hasCompactSupport (.of_compactSpace _)),he,sub_self,sub_zero]
    rfl
  rw [← hu]
  refine norm_integral_le_of_norm_le ((error_cont F G b⁻¹).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (.of_forall fun x => ?_)
  rw [norm_mul,phaseFun_apply,show scale (2*b) * ↑(height x) = ↑(b * height x) * Complex.I by
    unfold scale; push_cast; ring,Complex.norm_exp_ofReal_mul_I,mul_one]

private theorem shift_error_limit (F G : C(Point,ℂ)) :
    Tendsto (fun t => ∫ x, ‖shiftError F G t x‖ ∂uniform) (𝓝 0)
      (𝓝 (∫ x, ‖shiftError F G 0 x‖ ∂uniform)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖ + (‖G‖ + ‖G‖))
    (.of_forall fun t => (error_cont F G t).norm.aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · refine .of_forall fun t => .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm x) ((norm_sub_le _ _).trans
      (add_le_add (G.norm_coe_le_norm _) ?_)))
    rw [norm_mul,transverse_norm,mul_one]
    exact G.norm_coe_le_norm _
  · refine .of_forall fun x => Continuous.tendsto ?_ 0
    have hg := G.continuous.comp ((act_right (shiftFrame 0)).comp (shift_cont x))
    have ht : Continuous (fun t => transverse t x) := by
      unfold transverse
      fun_prop (disch := intros; positivity)
    exact (continuous_const.sub (continuous_const.sub (hg.mul ht))).norm

private def division (F : C(Point,ℂ)) (r : ℝ) (x : Point) :=
  F x / ((1+(r:ℂ))-transverse 0 x)

private theorem denom_lower {r : ℝ} (hr : 0 < r) (x : Point) :
    r ≤ ‖(1+(r:ℂ))-transverse 0 x‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [transverse_norm,← Complex.ofReal_one,← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith

private theorem division_cont (F : C(Point,ℂ)) {r : ℝ} (hr : 0 < r) :
    Continuous (division F r) :=
  F.continuous.div (continuous_const.sub (transverse_cont 0)) fun x =>
    norm_pos_iff.mp (hr.trans_le (denom_lower hr x))

private theorem division_limit (F : C(Point,ℂ)) :
    Tendsto (fun r : ℝ => ∫ x, ‖(r:ℂ) * division F r x‖ ∂uniform) (𝓝[>] 0) (𝓝 0) := by
  suffices h : Tendsto (fun r : ℝ => ∫ x, ‖(r:ℂ) * division F r x‖ ∂uniform) (𝓝[>] 0)
      (𝓝 (∫ _x : Point, (0:ℝ) ∂uniform)) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (continuous_const.mul (division_cont F hr)).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      division,norm_div,← mul_div_assoc,div_le_iff₀ (hr.trans_le (denom_lower hr x)),mul_comm]
    exact mul_le_mul (F.norm_coe_le_norm _) (denom_lower hr x) hr.le (norm_nonneg _)
  · filter_upwards [transverse_ae] with x hx
    have h : ContinuousAt (fun r : ℝ => ‖(r:ℂ) * division F r x‖) 0 := by
      unfold division
      fun_prop (disch := simp [sub_ne_zero.mpr (Ne.symm hx)])
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem phase_oscillation (F : C(Point,ℂ)) :
    Tendsto (fun b : ℝ => ∫ x, F x * phaseFun (2*b) x ∂uniform)
      (Bornology.cobounded ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and ((division_limit F).eventually_lt_const hε)).exists
  change 0 < r at hr
  let G : C(Point,ℂ) := ⟨division F r,division_cont F hr⟩
  have h₀ (x : Point) : shiftError F G 0 x = (r:ℂ) * division F r x := by
    have he : shifted 0 x = x := Subtype.ext (Submodule.reflection_reflection _ _)
    have hn := norm_pos_iff.mp (hr.trans_le (denom_lower hr x))
    simp only [shiftError,he,G,ContinuousMap.coe_mk,division]
    field_simp
    ring
  have h := (shift_error_limit F G).comp (tendsto_inv₀_cobounded (α := ℝ))
  simp only [h₀] at h
  filter_upwards [h.eventually_lt_const hr',tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (0:ℝ))] with b hb hbn
  rw [dist_zero_right]
  exact (shift_bound F G (norm_pos_iff.mp hbn)).trans_lt hb

end Pendulum.Spherical
