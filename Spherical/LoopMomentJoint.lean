module

public import Spherical.LoopDist
public import Spherical.LoopMoment

/-!
# Fourth moments on finite observation meshes

Integrate out the base point of a loop to combine the two heat intervals
outside the observed increment. At either endpoint the base point already
is one of the observations. Equal times and the pair of endpoints give
zero increments.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory

private def bridge4 (T r : ℝ) : ℂ :=
  ∫ y, ∫ z, K r (y,z) * K (T-r) (z,y) * (dist y z ^ 4 : ℝ) ∂uniform ∂uniform

private theorem bridge4_re {T r : ℝ} (hr : 0 < r) (hu : r < T) :
    (bridge4 T r).re =
      ∫ y, ∫ z, ‖K r (y,z)‖ * ‖K (T-r) (z,y)‖ * dist y z ^ 4 ∂uniform ∂uniform := by
  suffices h : bridge4 T r = ((∫ y, ∫ z, ‖K r (y,z)‖ * ‖K (T-r) (z,y)‖ *
      dist y z ^ 4 ∂uniform ∂uniform : ℝ) : ℂ) by rw [h, Complex.ofReal_re]
  rw [bridge4, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← K_real hr, ← K_real (sub_pos.mpr hu)]

private theorem joint_interior {T s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    joint T [s,t] (dist4 s t) = bridge4 T (t-s) := by
  let f := fun x y z : Point => K s (x,y) *
    (K (t-s) (y,z) * (K (T-t) (z,x) * (dist y z ^ 4 : ℝ)))
  have hf : Integrable (Function.uncurry fun x y => ∫ z, f x y z ∂uniform)
      (uniform.prod uniform) := by
    apply cint
    apply param (f := fun p : Point × Point => f p.1 p.2)
    unfold Function.uncurry f
    fun_prop
  have hf' (y : Point) : Integrable (Function.uncurry fun x z => f x y z)
      (uniform.prod uniform) := by
    apply cint
    unfold Function.uncurry f
    fun_prop
  simp only [joint, tail, sub_zero, dist4, ContinuousMap.coe_mk, Function.update_self,
    Function.update_of_ne hst.ne, ← integral_const_mul]
  rw [integral_integral_swap hf, bridge4]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [integral_integral_swap (hf' y)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  have h (x : Point) : f x y z =
      K (t-s) (y,z) * (K (T-t) (z,x) * K s (x,y)) * (dist y z ^ 4 : ℝ) := by
    unfold f
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_const_mul, K_comp (sub_pos.mpr ht) hs,
    show T-t+s=T-(t-s) by ring]

private theorem joint_dist4 {T s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) (hu : t-s < T) :
    joint T (interior T [s,t]) (dist4 s t) = bridge4 T (t-s) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · rw [sub_zero] at hu
    simp [interior, hst, hu, joint, tail, dist4, hst.ne, bridge4, mul_assoc]
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp [interior, hs, hst, joint, tail, dist4, hst.ne', bridge4]
    refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
    dsimp only
    rw [K_symm hs x y, K_symm (sub_pos.mpr hst) x y, dist_comm y x]
    ring
  · have e : interior T [s,t] = [s,t] := by
      simp [interior, hs, hs.trans hst, ht, hst.trans ht]
    rw [e, joint_interior hs hst ht]

/-- Uniform fourth moment bound for all pairs of observation times, with
the unnormalized joint measures of the closed heat path. -/
theorem joint_moment {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (joint T (interior T [s,t]) (dist4 s t)).re ≤ C * (s-t)^2 := by
  obtain ⟨C,hC,h⟩ := bridge_moment hT
  refine ⟨C,hC,fun s t hs hst ht => ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst
  · by_cases hi : 0 < s ∧ s < T <;> simp [interior, hi, joint, tail, dist4]
  by_cases hu : t-s < T
  · rw [joint_dist4 hs hst ht hu, bridge4_re (sub_pos.mpr hst) hu, sub_sq_comm s t]
    exact h _ (sub_pos.mpr hst) hu
  · have hs' : s = 0 := by linarith
    have ht' : t = T := by linarith
    subst s t
    simp [interior, joint, tail, dist4]
    positivity

end Pendulum.Spherical.Loop
