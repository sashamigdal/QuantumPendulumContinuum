module

public import Spherical.Addition
public import Spherical.FreeLimit

/-!
# The spherical heat kernel

The sphere carries uniform probability measure, so the degree-l zonal
kernel has diagonal value 2l+1. Positive heat time gives a series that
converges absolutely in the uniform norm on the product of two spheres.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

/-- The kernel of the orthogonal projection onto the degree-l modes. -/
def zonalKernel (l : ℕ) : C(Point × Point,ℂ) :=
  ∑ j ∈ Finset.range (2*l+1), (star (mode (l*l+j))).comp ContinuousMap.fst *
    (mode (l*l+j)).comp ContinuousMap.snd

theorem zonalKernel_sum (l : ℕ) :
    zonalKernel l = ∑ j ∈ Finset.range (2*l+1),
      (star (mode (l*l+j))).comp ContinuousMap.fst *
      (mode (l*l+j)).comp ContinuousMap.snd := rfl

theorem zonalKernel_apply (l : ℕ) (x y : Point) :
    zonalKernel l (x,y) = (2*l+1 : ℂ) * leg l ((1-⟪x.val,y.val⟫)/2) := by
  rw [zonalKernel_sum, sum_apply]
  exact addition l x y

theorem zonalKernel_bound (l : ℕ) : ‖zonalKernel l‖ ≤ 2*l+1 := by
  apply ((zonalKernel l).norm_le (by positivity : 0 ≤ 2*(l:ℝ)+1)).mpr
  rintro ⟨x,y⟩
  rw [zonalKernel_apply, norm_mul]
  have h : ‖(2*l+1 : ℂ)‖ = 2*l+1 := by
    exact_mod_cast (show ‖(2*l+1 : ℝ)‖ = 2*l+1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  rw [h]
  exact mul_le_of_le_one_right (by positivity) (addition_bound l x y)

/-- The heat kernel for the generator Δ, evaluated at return time s.
The multiplier `freeHeat` uses Δ/4, hence its argument 4s. -/
def returnKernel (s : ℝ) : C(Point × Point,ℂ) :=
  ∑' l, (freeHeat (4*s) l : ℂ) • zonalKernel l

theorem returnKernel_sum (s : ℝ) (hs : 0 < s) :
    HasSum (fun l => (freeHeat (4*s) l : ℂ) • zonalKernel l) (returnKernel s) := by
  unfold returnKernel
  apply Summable.hasSum
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (free_heat_summable (t := 4*s) (by positivity))
  intro l
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freeHeat_pos _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (zonalKernel_bound l) (freeHeat_pos _ _).le

/-- The pointwise Legendre series at positive time, in the normalization
of the spherical walk. -/
theorem returnKernel_apply (s : ℝ) (hs : 0 < s) (x y : Point) :
    returnKernel s (x,y) = ∑' l : ℕ, (2*l+1 : ℂ) *
      Real.exp (-s * l * (l+1 : ℝ)) * leg l ((1-⟪x.val,y.val⟫)/2) := by
  rw [← (hasSum_apply (returnKernel_sum s hs) (x,y)).tsum_eq]
  apply tsum_congr
  intro l
  rw [smul_apply, smul_eq_mul, zonalKernel_apply, freeHeat,
    show -(4*s) * l * (l+1 : ℝ) / 4 = -s * l * (l+1 : ℝ) by ring]
  ring

end Pendulum.Spherical
