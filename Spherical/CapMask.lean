module

public import Spherical.Difference

/-!
# A continuous cutoff near the two polar caps

The transition region is expressed in transverse Cartesian coordinates.
Outside a square of half-width 4/(a k √k) the multiplier equals one.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

def maskValue (a : ℝ) (k : ℕ) (x : Point) : ℝ :=
  min 1 (max 0 (a*k*Real.sqrt k*max |x.val 1| |x.val 2| / 2 - 1))

def mask (a : ℝ) (k : ℕ) : C(Point,ℂ) :=
  ⟨fun x => ↑(maskValue a k x),by unfold maskValue; fun_prop⟩

theorem maskValue_range (a : ℝ) (k : ℕ) (x : Point) :
    0 ≤ maskValue a k x ∧ maskValue a k x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem mask_unit (a : ℝ) (k : ℕ) (x : Point) : ‖mask a k x‖ ≤ 1 := by
  obtain ⟨h,h'⟩ := maskValue_range a k x
  simpa only [mask,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_of_nonneg h] using h'

theorem mask_compl_unit (a : ℝ) (k : ℕ) (x : Point) : ‖1 - mask a k x‖ ≤ 1 := by
  obtain ⟨h,h'⟩ := maskValue_range a k x
  rw [mask,ContinuousMap.coe_mk,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h')]
  exact sub_le_self _ h

theorem mask_eq_one {a : ℝ} {k : ℕ} {x : Point}
    (hx : 4 ≤ a*k*Real.sqrt k*max |x.val 1| |x.val 2|) : mask a k x = 1 := by
  rw [mask,ContinuousMap.coe_mk,maskValue,min_eq_left
    (le_max_of_le_right (by linarith only [hx])),Complex.ofReal_one]

theorem mask_eq_zero {a : ℝ} {k : ℕ} {x : Point}
    (hx : a*k*Real.sqrt k*max |x.val 1| |x.val 2| ≤ 2) : mask a k x = 0 := by
  rw [mask,ContinuousMap.coe_mk,maskValue,max_eq_left (by linarith only [hx]),
    min_eq_right zero_le_one,Complex.ofReal_zero]

theorem mask_lipschitz {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ x y : Point, ‖mask a k x - mask a k y‖ ≤ (a*k*Real.sqrt k) * ‖x.val-y.val‖ := by
  intro x y
  have h (i : Fin 3) : abs (|x.val i| - |y.val i|) ≤ ‖x.val-y.val‖ := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    simpa only [axis_inner,PiLp.sub_apply,axis_norm,one_mul] using
      abs_real_inner_le_norm (axis i) (x.val-y.val)
  simp only [mask,ContinuousMap.coe_mk,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,maskValue]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [sub_sub_sub_cancel_right,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a*k*Real.sqrt k)]
  refine (div_le_self (by positivity) (by norm_num : 1 ≤ |(2:ℝ)|)).trans ?_
  exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (h 1) (h 2))) (by positivity)

theorem mask_contraction (a : ℝ) (k : ℕ) (v : Modes) :
    ‖(Weight.ofC (mask a k)).matrix v‖ ≤ ‖v‖ := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    have he : (Weight.ofC (mask a k)).matrix (transformC f) = transformC (mask a k * f) :=
      Weight.matrix_ofC _ _
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he,transformC_norm_sq,transformC_norm_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    filter_upwards with x
    rw [mul_apply,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (mask_unit a k x)) _

end Pendulum.Spherical
