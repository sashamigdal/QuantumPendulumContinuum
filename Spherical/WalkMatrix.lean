module

public import Spherical.Multiplication
public import Spherical.Cyclic
public import Spherical.WalkIntegral
public import Spherical.HeatKernel

/-!
# Weighted Markov expectations in spherical coordinates

The initial and terminal directions remain distinct in the open walk.
Testing its two endpoints against the degree-l reproducing kernel
extracts exactly the 2l+1 diagonal entries of the operator product.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace

def walkWeight (β : ℝ) (L : List Weight) (w : Weight) : Weight :=
  ⟨walkFun β L w, walkFun_measurable β L w.measurable,
    walkFun_bounded β L w.measurable w.bounded⟩

def walkMatrix (β : ℝ) (L : List Weight) : Op := matrixWord β (L.map Weight.matrix)

theorem walkMatrix_class (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Weight)
    (hn : 6 ≤ L.length) : TraceClass (walkMatrix β L) :=
  matrixWord_class β h _ (by simpa)

theorem fourier_walk (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Weight) (w : Weight) :
    fourier (walkWeight β L w).vec = walkMatrix β L (fourier w.vec) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    let v := walkWeight β L w
    change _ = a.matrix (fullStep β (walkMatrix β L (fourier w.vec)))
    rw [← ih, ← Weight.fourier_avg _ β h, Weight.matrix_apply]
    congr 1
    apply Lp.ext
    filter_upwards [(walkWeight β (a :: L) w).vec_ae, a.multiplier_ae (v.avg β).vec,
      (v.avg β).vec_ae] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl

def diagonal (A : Op) (i : ℕ) : ℂ := ⟪basis i, A (basis i)⟫_ℂ

theorem walk_diagonal (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Weight) (i : ℕ) :
    diagonal (walkMatrix β L) i =
      ∫ x, conj (mode i x) * walkFun β L (mode i) x ∂uniform := by
  have e := (walkWeight β L (Weight.ofC (mode i))).coeff_integral i
  rw [fourier_walk β h, Weight.vec_ofC, fourier_mode] at e
  rw [diagonal, ← show (walkMatrix β L (basis i)) i =
      ∫ x, conj (mode i x) * walkFun β L (mode i) x ∂uniform from e]
  simp [basis, lp.inner_single_left, RCLike.inner_apply]

theorem walk_degree (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Weight) (l : ℕ) :
    walkCLM β L (zonalKernel l) =
      ∑ j ∈ range (2*l+1), diagonal (walkMatrix β L) (l*l+j) := by
  rw [zonalKernel_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [walk_separable, walk_diagonal β h]
  rfl

end Pendulum.Spherical
