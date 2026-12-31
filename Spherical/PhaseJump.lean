module

public import Spherical.FieldRotation
public import Spherical.Difference

/-!
# Detecting a large phase with small rotations

Take the two opposite tilts of the polar axis. Adding their phase
increments cancels the transverse coordinate. Subtracting them cancels
the height. At angular scales |b|⁻¹ᐟ² and |b|⁻¹, respectively, this
detects all three coordinates without any exceptional polar caps.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace PhaseJump

def rot (g : Frame) (θ : ℝ) := g⁻¹ * turnFrame (Circle.exp θ) * g

def jump (b : ℝ) (g : Frame) (θ : ℝ) (x : Point) :=
  ‖phaseFun (2*b) (act (rot g θ) x) - phaseFun (2*b) x‖^2

def first : Frame := frame ⟨axis 1,by simp⟩
def second : Frame := frame ⟨axis 2,by simp⟩

private theorem first_z (x : Point) : (act first x).val 1 = height x := by
  have he : first.val north.val = axis 1 := frame_north _
  rw [act_val,← axis_inner,← he,Unitary.inner_map_map]
  exact axis_inner _ _

private theorem second_z (x : Point) : (act second x).val 2 = height x := by
  have he : second.val north.val = axis 2 := frame_north _
  rw [act_val,← axis_inner,← he,Unitary.inner_map_map]
  exact axis_inner _ _

private theorem first_y (x : Point) : (act first x).val 2 = x.val 2 := by
  change ((Submodule.span ℝ {axis 0 - axis 1})ᗮ.reflection x.val) 2 = _
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp [axis,EuclideanSpace.single]

private theorem second_x (x : Point) : (act second x).val 1 = x.val 1 := by
  change ((Submodule.span ℝ {axis 0 - axis 2})ᗮ.reflection x.val) 1 = _
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp [axis,EuclideanSpace.single]

theorem rot_first (x : Point) (θ : ℝ) :
    height (act (rot first θ) x) = Real.cos θ * height x - Real.sin θ * x.val 2 := by
  have h (y : Point) : height (act first⁻¹ y) = y.val 1 := by
    rw [← first_z,← act_mul,mul_inv_cancel,act_one]
  change height (act first⁻¹ (turn (Circle.exp θ) (act first x))) = _
  rw [h]
  simpa [-act_val,horizontal,Circle.coe_exp,first_z,first_y] using
    congrArg Complex.re (horizontal_turn (Circle.exp θ) (act first x))

theorem rot_second (x : Point) (θ : ℝ) :
    height (act (rot second θ) x) = Real.cos θ * height x + Real.sin θ * x.val 1 := by
  have h (y : Point) : height (act second⁻¹ y) = y.val 2 := by
    rw [← second_z,← act_mul,mul_inv_cancel,act_one]
  change height (act second⁻¹ (turn (Circle.exp θ) (act second x))) = _
  rw [h]
  simpa [-act_val,horizontal,Circle.coe_exp,second_z,second_x] using
    congrArg Complex.im (horizontal_turn (Circle.exp θ) (act second x))

private def wave (s : ℝ) := Complex.exp ((s:ℂ) * Complex.I)

private theorem wave_norm (s : ℝ) : ‖wave s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem wave_diff (a b : ℝ) : ‖wave a - wave b‖ = ‖wave (a-b) - 1‖ := by
  have h : wave a = wave (a-b)*wave b := by
    unfold wave
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [h,← sub_one_mul,norm_mul,wave_norm,mul_one]

private theorem jump_wave (b : ℝ) (g : Frame) (θ : ℝ) (x : Point) :
    jump b g θ x = ‖wave (b*(height (act (rot g θ) x)-height x)) - 1‖^2 := by
  have h (y : Point) : phaseFun (2*b) y = wave (b*height y) := by
    rw [phaseFun_apply,wave,scale]
    push_cast
    congr 1
    ring
  rw [jump,h,h,wave_diff,mul_sub]

private theorem wave_lower {s : ℝ} (hs : |s| ≤ 2) :
    s^2 / 4 ≤ ‖wave s - 1‖^2 := by
  have hc : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]
  have h := Real.cos_le_one_sub_mul_cos_sq (hs.trans Real.two_le_pi)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    wave_norm,Complex.normSq_one,map_one,mul_one,wave,Complex.exp_ofReal_mul_I_re]
  linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg s)]

private theorem wave_pair_sub (a b : ℝ) (h : |a-b| ≤ 2) :
    (a-b)^2/8 ≤ ‖wave a - 1‖^2 + ‖wave b - 1‖^2 := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (wave a) 1 (wave b)
  rw [wave_diff,norm_sub_rev 1] at ht
  linarith only [wave_lower h,pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (‖wave a - 1‖ - ‖wave b - 1‖)]

private theorem wave_pair_add (a b : ℝ) (h : |a+b| ≤ 2) :
    (a+b)^2/8 ≤ ‖wave a - 1‖^2 + ‖wave b - 1‖^2 := by
  have he : ‖wave (-b) - 1‖ = ‖wave b - 1‖ := by
    have hz : wave 0 = 1 := by simp [wave]
    simpa only [zero_sub,hz,norm_sub_rev (1:ℂ)] using (wave_diff 0 b).symm
  simpa only [sub_neg_eq_add,he] using wave_pair_sub a (-b) (by simpa using h)


private theorem coordinate_pair {a b z s : ℝ} (hz : |z| ≤ 1)
    (hs : 1/4 ≤ |s| ∧ |s| ≤ 2) (he : a+b = s*z ∨ a-b = s*z) :
    z^2/128 ≤ ‖wave a - 1‖^2 + ‖wave b - 1‖^2 := by
  have hu : |s*z| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hs.2
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hs.1 2
  rw [sq_abs] at hl
  have hr : z^2/128 ≤ (s*z)^2/8 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg z)]
  apply hr.trans
  rcases he with h|h
  · rw [← h] at hu ⊢
    exact wave_pair_add a b hu
  · rw [← h] at hu ⊢
    exact wave_pair_sub a b hu

private theorem polar_coefficient {b : ℝ} (hb : 4 ≤ |b|) :
    let t := (Real.sqrt |b|)⁻¹
    1/4 ≤ |2*b*(Real.cos t - 1)| ∧ |2*b*(Real.cos t - 1)| ≤ 2 := by
  let t := (Real.sqrt |b|)⁻¹
  have hp : 0 < |b| := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have ht₂ : |b| * t^2 = 1 := by
    rw [show t = _ from rfl,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']
  have hc : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]
  have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ Real.pi by
    rw [abs_of_pos ht]; linarith [Real.two_le_pi])
  have hl : t^2/8 ≤ 1 - Real.cos t := by
    linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg t)]
  dsimp only
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  constructor
  · linarith only [ht₂,mul_le_mul_of_nonneg_left hl hp.le]
  · linarith only [ht₂,mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := t)) hp.le]

private theorem transverse_coefficient {b : ℝ} (hb : 4 ≤ |b|) :
    1/4 ≤ |2*b*Real.sin |b|⁻¹| ∧ |2*b*Real.sin |b|⁻¹| ≤ 2 := by
  have hp : 0 < |b| := by linarith
  have ht : |b|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs := Real.mul_le_sin (by positivity : 0 ≤ |b|⁻¹) (by linarith [Real.two_le_pi])
  have hl : (1:ℝ)/2 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hs' := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ |b|⁻¹)).trans hs
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg ((by positivity : 0 ≤ 1/2 * |b|⁻¹).trans hs')]
  constructor
  · linarith only [mul_inv_cancel₀ hp.ne',mul_le_mul_of_nonneg_left hs' hp.le]
  · linarith only [mul_inv_cancel₀ hp.ne',mul_le_mul_of_nonneg_left
      (Real.sin_le (by positivity : 0 ≤ |b|⁻¹)) hp.le]

private theorem jump_pointwise {b : ℝ} (hb : 4 ≤ |b|) (x : Point) :
    let t := (Real.sqrt |b|)⁻¹
    let s := |b|⁻¹
    1/128 ≤ (jump b first t x + jump b first (-t) x) +
      (jump b first s x + jump b first (-s) x) +
      (jump b second s x + jump b second (-s) x) := by
  have hz (i : Fin 3) : |x.val i| ≤ 1 := by
    simpa only [axis_inner,axis_norm,point_norm,mul_one] using abs_real_inner_le_norm (axis i) x.val
  let t := (Real.sqrt |b|)⁻¹
  let s := |b|⁻¹
  have h₀ : (x.val 0)^2/128 ≤ jump b first t x + jump b first (-t) x := by
    rw [jump_wave,jump_wave,rot_first,rot_first,Real.cos_neg,Real.sin_neg]
    exact coordinate_pair (hz 0) (polar_coefficient hb) (Or.inl (by unfold height t; ring))
  have h₁ : (x.val 1)^2/128 ≤ jump b second s x + jump b second (-s) x := by
    rw [jump_wave,jump_wave,rot_second,rot_second,Real.cos_neg,Real.sin_neg]
    exact coordinate_pair (hz 1) (transverse_coefficient hb) (Or.inr (by unfold s; ring))
  have h₂ : (x.val 2)^2/128 ≤ jump b first s x + jump b first (-s) x := by
    rw [add_comm,jump_wave,jump_wave,rot_first,rot_first,Real.cos_neg,Real.sin_neg]
    exact coordinate_pair (hz 2) (transverse_coefficient hb) (Or.inr (by unfold s; ring))
  dsimp only
  linarith only [h₀,h₁,h₂,point_sq x]


private def testSum (b : ℝ) (P : Frame → ℝ → ℝ) :=
  let t := (Real.sqrt |b|)⁻¹
  let s := |b|⁻¹
  (P first t + P first (-t)) + (P first s + P first (-s)) +
    (P second s + P second (-s))

private theorem test_sum_lower {b : ℝ} (hb : 4 ≤ |b|) (f : C(Point,ℂ)) :
    (1/128:ℝ) * ‖transformC f‖^2 ≤
      testSum b (fun g θ => ∫ x, jump b g θ x * ‖f x‖^2 ∂uniform) := by
  have hi (g : Frame) (θ : ℝ) : Integrable (fun x => jump b g θ x * ‖f x‖^2) uniform :=
    Continuous.integrable_of_hasCompactSupport (by unfold jump; fun_prop) (.of_compactSpace _)
  rw [transformC_norm_sq,← integral_const_mul]
  unfold testSum
  dsimp only
  simp_rw [← integral_add (hi _ _) (hi _ _)]
  have hi' (g : Frame) (θ : ℝ) : Integrable (fun x =>
      jump b g θ x * ‖f x‖^2 + jump b g (-θ) x * ‖f x‖^2) uniform := (hi _ _).add (hi _ _)
  erw [← integral_add (hi' _ _) (hi' _ _),← integral_add
    ((hi' _ _).add (hi' _ _)) (hi' _ _)]
  apply integral_mono
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  · exact Continuous.integrable_of_hasCompactSupport (by unfold jump; fun_prop) (.of_compactSpace _)
  intro x
  simpa only [add_mul,Pi.add_apply] using mul_le_mul_of_nonneg_right (jump_pointwise hb x) (sq_nonneg ‖f x‖)

private theorem test_large {b v : ℝ} (hb : 4 ≤ |b|) (hv : 0 ≤ v)
    (P : Frame → ℝ → ℝ) (hp : 1/128 * v ≤ testSum b P) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ |b|⁻¹ ∧ 1/10000 * v ≤ P g θ := by
  let t := (Real.sqrt |b|)⁻¹
  let s := |b|⁻¹
  have ht : t^2 ≤ s := by
    unfold t s
    rw [inv_pow,Real.sq_sqrt (abs_nonneg _)]
  have hs : s^2 ≤ s := pow_le_of_le_one (by unfold s; positivity)
    (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  by_contra! h
  have ht' : (-t)^2 ≤ s := by rwa [neg_sq]
  have hs' : (-s)^2 ≤ s := by rwa [neg_sq]
  dsimp only [testSum] at hp
  linarith only [hp,h first t ht,h first (-t) ht',h first s hs,h first (-s) hs',
    h second s hs,h second (-s) hs',hv]

private theorem opposite_turn (g : Frame) (θ : ℝ) (x : Point) :
    act (rot g (-θ)) (act (rot g θ) x) = x := by
  have hu (y : Point) : turn (Circle.exp (-θ)) (turn (Circle.exp θ) y) = y := by
    apply point_ext (by simp)
    rw [horizontal_turn,horizontal_turn,← mul_assoc,← Circle.coe_mul,Circle.exp_neg,
      inv_mul_cancel,Circle.coe_one,one_mul]
  simp only [rot,act_mul]
  rw [← act_mul g g⁻¹,mul_inv_cancel,act_one]
  change act g⁻¹ (turn (Circle.exp (-θ)) (turn (Circle.exp θ) (act g x))) = _
  rw [hu,← act_mul,inv_mul_cancel,act_one]

def spinJump (b : ℝ) (v : Modes) (g : Frame) (θ : ℝ) :=
  ‖spin (rot g (-θ)) (phase (2*b) v) - phase (2*b) (spin (rot g (-θ)) v)‖^2

theorem spin_jump_eq (b : ℝ) (f : C(Point,ℂ)) (g : Frame) (θ : ℝ) :
    spinJump b (transformC f) g θ =
      ∫ x, jump b g θ x * ‖f x‖^2 ∂uniform := by
  have h (F : C(Point,ℂ)) : phase (2*b) (transformC F) = transformC (phaseFun (2*b)*F) :=
    (fourier_phase _ F).symm
  rw [spinJump,h,spin_apply,spin_apply,h,← map_sub,transformC_norm_sq]
  have hp := act_preserving (rot g θ)
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by
    exact (show Continuous _ by fun_prop).aestronglyMeasurable)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull,sub_apply,mul_apply,ContinuousMap.coe_mk,opposite_turn,← sub_mul,
    norm_mul,mul_pow,jump,norm_sub_rev (phaseFun (2*b) x)]

private theorem spin_sum_lower {b : ℝ} (hb : 4 ≤ |b|) (v : Modes) :
    (1/128:ℝ) * ‖v‖^2 ≤ testSum b (spinJump b v) := by
  induction v using transformC_dense.induction_on with
  | hp =>
    apply isClosed_le (by fun_prop)
    unfold testSum spinJump
    fun_prop
  | ih f =>
    have he : spinJump b (transformC f) = fun g θ =>
        ∫ x, jump b g θ x * ‖f x‖^2 ∂uniform :=
      funext fun g => funext fun θ => spin_jump_eq b f g θ
    rw [he]
    exact test_sum_lower hb f

end PhaseJump
open PhaseJump

theorem phase_jump_loss {b : ℝ} (hb : 4 ≤ |b|) (f : C(Point,ℂ)) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ |b|⁻¹ ∧ (1/10000:ℝ)*‖transformC f‖^2 ≤
      ∫ x, ‖phaseFun (2*b) (act (g⁻¹ * turnFrame (Circle.exp θ) * g) x) - phaseFun (2*b) x‖^2 *
        ‖f x‖^2 ∂uniform :=
  test_large hb (sq_nonneg _) _ (test_sum_lower hb f)

theorem phase_spin_loss {b : ℝ} (hb : 4 ≤ |b|) (v : Modes) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ |b|⁻¹ ∧ (1/10000:ℝ)*‖v‖^2 ≤
      ‖spin (g⁻¹*turnFrame (Circle.exp θ)*g) (phase (2*b) v) -
        phase (2*b) (spin (g⁻¹*turnFrame (Circle.exp θ)*g) v)‖^2 := by
  obtain ⟨g,θ,hθ,h⟩ := test_large hb (sq_nonneg _) _ (spin_sum_lower hb v)
  exact ⟨g,-θ,by rwa [neg_sq],h⟩

end Pendulum.Spherical
