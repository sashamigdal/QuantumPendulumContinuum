module

public import Spherical.Contact

/-!
# Uniform removal of the smaller contact terms

Here X and Y are the physical unit directions at the marks, before
inserting the parity signs. The sum of the two projected means is
(1 + X·Y)(X-Y)·A. The bilinear term in the two uncentered curls is
kept explicitly, since its pointwise bound alone does not suffice.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

namespace MarkEdge

def radial (x y A : Space) := (1 + ⟪x,y⟫) * ⟪x-y,A⟫

theorem radial_project (x y A : Space) :
    radial x y A = ⟪x, A - ⟪y,A⟫ • y⟫ - ⟪y, A - ⟪x,A⟫ • x⟫ := by
  simp only [radial, inner_sub_left, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm x y]
  ring

private theorem unit_dot {x : Space} (hx : ‖x‖ = 1) (A : Space) :
    |⟪x,A⟫| ≤ ‖A‖ := by simpa [hx] using abs_real_inner_le_norm x A

theorem meanTerm_bound {u v : MarkEdge} {x y : Space} (hu : u.regular) (hv : v.regular)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {s : ℝ}
    (hux : ‖u.jump + x‖ ≤ s) (hvy : ‖v.jump + y‖ ≤ s) (A : Space) :
    |u.meanTerm v A - radial x y A| ≤ 8*s*‖A‖ := by
  have h₁ : |⟪u.jump,v.jump⟫ - ⟪x,y⟫| ≤ 2*s := by
    have hu' := (unit_dot hv.1 (u.jump+x)).trans hux
    have hv' := (unit_dot hx (v.jump+y)).trans hvy
    rw [inner_add_right, real_inner_comm u.jump v.jump, real_inner_comm x v.jump] at hu'
    rw [inner_add_right] at hv'
    rw [abs_le] at *
    constructor <;> linarith
  have h₂ : |⟪v.jump-u.jump,A⟫ - ⟪x-y,A⟫| ≤ 2*s*‖A‖ := by
    have hb (z : Space) (hz : ‖z‖ ≤ s) :=
      (abs_real_inner_le_norm z A).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    have hu' := hb _ hux
    have hv' := hb _ hvy
    simp only [inner_add_left, inner_sub_left, abs_le] at *
    constructor <;> linarith
  have h₃ : |1+⟪u.jump,v.jump⟫| ≤ 2 := by
    have := unit_dot hu.1 v.jump
    rw [hv.1, abs_le] at this
    rw [abs_le]
    constructor <;> linarith
  have h₄ : |⟪x-y,A⟫| ≤ 2*‖A‖ := by
    rw [inner_sub_left]
    exact (abs_sub _ _).trans (by linarith [unit_dot hx A, unit_dot hy A])
  rw [meanTerm, radial, show (1 + ⟪u.jump,v.jump⟫) * ⟪v.jump - u.jump,A⟫ -
      (1 + ⟪x,y⟫) * ⟪x-y,A⟫ =
      (1 + ⟪u.jump,v.jump⟫) * (⟪v.jump-u.jump,A⟫ - ⟪x-y,A⟫) +
      (⟪u.jump,v.jump⟫ - ⟪x,y⟫) * ⟪x-y,A⟫ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith only [mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num),
    mul_le_mul h₁ h₄ (abs_nonneg _) ((abs_nonneg _).trans h₁)]

private theorem perturbed_dot {x y : Space} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s)
    (A : Space) :
    |⟪x-A,y-A⟫ - ⟪x,y⟫| ≤ 2*s*‖A‖ + ‖A‖^2 := by
  have h (z : Space) (hz : ‖z‖ ≤ s) := (abs_real_inner_le_norm z A).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have h₁ := abs_le.mp (h x hx)
  have h₂ := abs_le.mp (h y hy)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y A,
    real_inner_self_eq_norm_sq, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖A‖]

theorem curl_bound {u v : MarkEdge} (hu : u.regular) (hv : v.regular)
    {s : ℝ} (hx : ‖u.mid‖ ≤ s) (hy : ‖v.mid‖ ≤ s) (A : Space) :
    |u.curl A ⬝ᵥ v.curl A - u.curl 0 ⬝ᵥ v.curl 0| ≤ 4*s*‖A‖ + 2*‖A‖^2 := by
  have h₁ : |(⟪u.mid-A,v.mid-A⟫ - ⟪u.mid,v.mid⟫) * ⟪u.jump,v.jump⟫| ≤
      2*s*‖A‖ + ‖A‖^2 := by
    rw [abs_mul]
    have h := unit_dot hu.1 v.jump
    rw [hv.1] at h
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (perturbed_dot hx hy A)
  have h₂ : |⟪u.mid-A,v.jump⟫ * ⟪u.jump,v.mid-A⟫ - ⟪u.mid,v.jump⟫ * ⟪u.jump,v.mid⟫| ≤
      2*s*‖A‖ + ‖A‖^2 := by
    rw [inner_sub_left, inner_sub_right, real_inner_comm v.jump A, real_inner_comm v.jump u.mid]
    have p := mul_le_mul ((unit_dot hv.1 u.mid).trans hx) (unit_dot hu.1 A)
      (abs_nonneg _) ((norm_nonneg _).trans hx)
    have q := mul_le_mul ((unit_dot hu.1 v.mid).trans hy) (unit_dot hv.1 A)
      (abs_nonneg _) ((norm_nonneg _).trans hy)
    have r := mul_le_mul (unit_dot hv.1 A) (unit_dot hu.1 A) (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul, abs_le] at p q r
    rw [abs_le]
    constructor <;> linarith
  simp only [curl_dot, centered, sub_zero]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem correction_bound {u v : MarkEdge} (hu : u.regular) (hv : v.regular)
    {s : ℝ} (hx : ‖u.mid‖ ≤ s) (hy : ‖v.mid‖ ≤ s) (A : Space) (N : ℕ) :
    |u.correction v A N| ≤ (s+2*‖A‖)^2 / N := by
  have hs := (norm_nonneg _).trans hx
  have h (a b : MarkEdge) (ha : ‖a.mid‖ ≤ s) (hb : ‖b.mid‖ ≤ s) (hr : b.regular) :
      |⟪a.centered A,b.mid-b.project A⟫| ≤ (s+2*‖A‖)^2 := by
    have hp : ‖b.project A‖ ≤ 2*‖A‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hr.1, Real.norm_eq_abs]
      linarith [unit_dot hr.1 A]
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (by linarith [norm_nonneg A]))
      ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity))
  rw [correction, abs_div, abs_of_nonneg (show 0 ≤ 2*(N:ℝ) by positivity), div_eq_mul_inv,
    mul_inv_rev, div_eq_mul_inv]
  have hz := (abs_add_le _ _).trans (add_le_add (h u v hx hy hv) (h v u hy hx hu))
  linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ (N:ℝ)⁻¹ by positivity)]

end MarkEdge

end Pendulum.Spherical
