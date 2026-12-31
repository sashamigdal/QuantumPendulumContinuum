module

public import Spherical.CapMask
public import Spherical.PhaseJump

/-!
# Area of the polar caps under the uniform law

Rotation invariance gives the even moments of the height. Differentiation
takes place in the algebra of continuous functions on the compact sphere.
A high even power of the height then bounds the mass removed by the
cutoff at either pole.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

namespace CapArea

private def avgLinear : C(Point,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂uniform
  map_add' f g := by
    simp only [add_apply]
    exact integral_add (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' r f := integral_smul r f

private def avg : C(Point,ℝ) →L[ℝ] ℝ :=
  avgLinear.mkContinuous 1 fun f => by
    change ‖∫ x, f x ∂uniform‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := uniform) (.of_forall f.norm_coe_le_norm)

private def X (i : Fin 3) : C(Point,ℝ) := ⟨fun x => x.val i, by fun_prop⟩

private def tilt (i : Fin 3) (t : ℝ) := Real.cos t • X 0 + Real.sin t • X i

private def velocity (i : Fin 3) (t : ℝ) := -Real.sin t • X 0 + Real.cos t • X i

private theorem tilt_deriv (i : Fin 3) (t : ℝ) :
    HasDerivAt (tilt i) (velocity i t) t :=
  ((Real.hasDerivAt_cos t).smul_const (X 0)).add ((Real.hasDerivAt_sin t).smul_const (X i))

private theorem tilt_moment (i : Fin 3) (hi : i = 1 ∨ i = 2) (n : ℕ) (t : ℝ) :
    avg (tilt i t ^ n) = avg (X 0 ^ n) := by
  have h : ∃ g : Frame, ∀ x, tilt i t x = height (act g x) := by
    rcases hi with rfl|rfl
    · exact ⟨PhaseJump.rot PhaseJump.second t,fun x => (PhaseJump.rot_second x t).symm⟩
    · refine ⟨PhaseJump.rot PhaseJump.first (-t),fun x => ?_⟩
      rw [PhaseJump.rot_first,Real.cos_neg,Real.sin_neg,neg_mul,sub_neg_eq_add]
      rfl
  obtain ⟨g,hg⟩ := h
  change (∫ x, (tilt i t ^ n) x ∂uniform) = ∫ x, (X 0 ^ n) x ∂uniform
  simp only [pow_apply,hg]
  have hp := act_preserving g
  have hm : (∫ x, height (act g x)^n ∂uniform) = ∫ x, height x^n ∂uniform := by
    conv_rhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (by fun_prop)]
  exact hm

private theorem transverse_moment (i : Fin 3) (hi : i = 1 ∨ i = 2) (n : ℕ) :
    ((n:ℝ)+1) * avg (X 0 ^ n * X i ^ 2) = avg (X 0 ^ (n+2)) := by
  have h (t : ℝ) : avg (tilt i t ^ (n+1) * velocity i t) = 0 := by
    have ht := avg.hasFDerivAt.comp_hasDerivAt t ((tilt_deriv i t).pow (n+2))
    have he : avg ∘ (tilt i ^ (n+2)) = fun _ => avg (X 0 ^ (n+2)) :=
      funext (tilt_moment i hi _)
    rw [he] at ht
    have hd := ht.unique (hasDerivAt_const _ _)
    have hw : (↑(n+2:ℕ) : C(Point,ℝ)) * tilt i t ^ (n+2-1) * velocity i t =
        (↑(n+2:ℕ):ℝ) • (tilt i t ^ (n+1) * velocity i t) := by
      ext x
      simp only [mul_apply,pow_apply,natCast_apply_eq_const,
        smul_apply,smul_eq_mul,mul_assoc]
      rfl
    rw [hw,map_smul,smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  have hv : HasDerivAt (velocity i) (-X 0) 0 := by
    simpa only [Real.cos_zero,Real.sin_zero,neg_zero,neg_smul,one_smul,zero_smul,add_zero]
      using! (((Real.hasDerivAt_sin 0).neg).smul_const (X 0)).add
        ((Real.hasDerivAt_cos 0).smul_const (X i))
  have ht := avg.hasFDerivAt.comp_hasDerivAt 0 (((tilt_deriv i 0).pow (n+1)).mul hv)
  have he : avg ∘ ((tilt i ^ (n+1)) * velocity i) = fun _ => 0 := funext h
  rw [he] at ht
  have hd := ht.unique (hasDerivAt_const _ _)
  have ht₀ : tilt i 0 = X 0 := by simp [tilt]
  have hv₀ : velocity i 0 = X i := by simp [velocity]
  simp only [Pi.pow_apply,ht₀,hv₀,Nat.add_sub_cancel] at hd
  have he' : (↑(n+1:ℕ) : C(Point,ℝ)) * X 0 ^ n * X i * X i + X 0 ^ (n+1) * -X 0 =
      ((n:ℝ)+1) • (X 0 ^ n * X i ^ 2) - X 0 ^ (n+2) := by
    ext x
    simp only [mul_apply,pow_apply,natCast_apply_eq_const,
      smul_apply,smul_eq_mul,add_apply,sub_apply,neg_apply,Nat.cast_add,Nat.cast_one,one_apply]
    ring
  rw [he',map_sub,map_smul,smul_eq_mul] at hd
  exact sub_eq_zero.mp hd

private theorem height_moment_aux (n : ℕ) : (2*(n:ℝ)+1) * avg (X 0 ^ (2*n)) = 1 := by
  induction n with
  | zero =>
    change _ * (∫ x, (X 0 ^ (2*0)) x ∂uniform) = _
    simp
  | succ n ih =>
    have he : X 0 ^ (2*n) =
        X 0 ^ (2*n+2) + X 0 ^ (2*n) * X 1 ^ 2 + X 0 ^ (2*n) * X 2 ^ 2 := by
      ext x
      simp only [pow_apply,mul_apply,add_apply,X,ContinuousMap.coe_mk]
      linear_combination -(x.val 0 ^ (2*n)) * point_sq x
    have h₁ := transverse_moment 1 (Or.inl rfl) (2*n)
    have h₂ := transverse_moment 2 (Or.inr rfl) (2*n)
    rw [he,map_add,map_add] at ih
    rw [Nat.mul_succ]
    push_cast at *
    linarith only [ih,h₁,h₂]

end CapArea
open CapArea

theorem height_even_moment (n : ℕ) :
    (∫ x, height x ^ (2*n) ∂uniform) = 1 / (2*(n:ℝ)+1) := by
  rw [eq_div_iff (by positivity),mul_comm]
  have h := height_moment_aux n
  change (2*(n:ℝ)+1) * (∫ x, (X 0 ^ (2*n)) x ∂uniform) = 1 at h
  simp only [pow_apply] at h
  exact h

private theorem mask_by_moment {a : ℝ} {k n : ℕ} (ha : 0 < a)
    (hn : (n:ℝ) ≤ a^2*k^3/64) (x : Point) :
    ‖1 - mask a k x‖ ≤ 2 * height x ^ (2*n) := by
  rw [pow_mul]
  by_cases hx : 4 ≤ a*k*Real.sqrt k*max |x.val 1| |x.val 2|
  · rw [mask_eq_one hx,sub_self,norm_zero]
    positivity
  have h (i : Fin 3) (hi : |x.val i| ≤ max |x.val 1| |x.val 2|) :
      a^2 * k^3 * x.val i ^ 2 ≤ 16 := by
    have hu := (mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ a*k*Real.sqrt k)).trans (le_of_not_ge hx)
    have hs := pow_le_pow_left₀ (by positivity) hu 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sq_abs] at hs
    linarith only [hs]
  have he : 1 - height x ^ 2 = x.val 1 ^ 2 + x.val 2 ^ 2 := by
    unfold height
    linarith only [point_sq x]
  have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1 - height x ^ 2 by rw [he]; positivity)
  have hb := one_add_mul_le_pow (show -2 ≤ height x ^ 2 - 1 by nlinarith) n
  rw [add_sub_cancel] at hb
  refine (mask_compl_unit _ _ _).trans ?_
  linarith only [hb,ht,congrArg (fun z => a^2*(k:ℝ)^3*z) he,
    h 1 (le_max_left _ _),h 2 (le_max_right _ _)]

/-- The mean weight removed by one mask is of order k⁻³.
The estimate is uniform down to k = 1. -/
theorem cap_area {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      (∫ x, ‖1 - mask a k x‖ ∂uniform) ≤ C / (k:ℝ)^3 := by
  refine ⟨128 / a^2,by positivity,?_⟩
  intro k hk
  let n := ⌊a^2 * (k:ℝ)^3 / 64⌋₊
  have hn : (n:ℝ) ≤ a^2 * k^3/64 := Nat.floor_le (by positivity)
  have hn' : a^2 * k^3 /64 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine le_trans (b := ∫ x, 2 * height x ^ (2*n) ∂uniform) ?_ ?_
  · exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (.of_forall (mask_by_moment ha hn))
  · rw [integral_const_mul,height_even_moment]
    field_simp
    linarith only [hn',Nat.cast_nonneg (α := ℝ) n]

end Pendulum.Spherical
