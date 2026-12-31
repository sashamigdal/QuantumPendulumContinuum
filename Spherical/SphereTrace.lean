module

public import Spherical.WalkL2
public import Spherical.ClosedWalk

/-!
# Basis-independent trace on the geometric space

The operator on L² of the sphere is an ordered product of pointwise
multipliers and circle averages. For a walk with at least six steps
its diagonal is absolutely summable in every Hilbert basis and has
the same sum as the heat-regularized geometric return integral.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- The departure multiplier precedes the step in the operator product. -/
def walkOperator (β : ℝ) : List Weight → (SphereL2 →L[ℂ] SphereL2)
  | [] => 1
  | w :: L => w.multiplier * transport β * walkOperator β L

theorem fourier_operator (β : ℝ) (L : List Weight) (f : SphereL2) :
    fourier (walkOperator β L f) = walkMatrix β L (fourier f) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    change fourier (w.multiplier (transport β (walkOperator β L f))) = _
    rw [← Weight.matrix_apply, fourier_transport, ih]
    rfl

theorem walkOperator_ae (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Weight)
    (f : SphereL2) : ⇑(walkOperator β L f) =ᵐ[uniform] walkFun β L f := by
  have e := walkMatrix_apply_ae β h L f
  rwa [← fourier_operator, fourier.symm_apply_apply] at e

theorem spherical_averaging (β : ℝ) (h : 0 < β ∧ β < Real.pi) (f : SphereL2) :
    (⇑(transport β f) =ᵐ[uniform] fun x =>
      ∫ u : Circle, f (neighbor x β u) ∂TangentFrame.direction) ∧
    (∀ i : ℕ, fourier (transport β f) i = (p i.sqrt β : ℂ) * fourier f i) := by
  refine ⟨transport_ae β h f, fun i => ?_⟩
  rw [fourier_transport, fullStep_apply _ h]

private theorem trace_other_basis (A : Op) (hA : TraceClass A)
    (U : Modes ≃ₗᵢ[ℂ] Modes) :
    HasSum (fun i => ⟪U (basis i), A (U (basis i))⟫_ℂ) (diagonalTrace A) := by
  let V : Op := U.toContinuousLinearEquiv.toContinuousLinearMap
  let W : Op := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hVW : V * W = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    exact U.apply_symm_apply x
  have H : HasSum (fun i => ⟪basis i, (W * (A * V)) (basis i)⟫_ℂ)
      (diagonalTrace (W * (A * V))) := ((hA.right V).left W).summable.hasSum
  rw [(hA.right V).cyclic, mul_assoc, hVW, mul_one] at H
  refine H.congr_fun fun i => ?_
  change _ = ⟪basis i, U.symm (A (U (basis i)))⟫_ℂ
  rw [← U.inner_map_map (basis i) (U.symm _), U.apply_symm_apply]

/-- In any orthonormal basis, the sum of the diagonal entries of the
weighted spherical walk equals its geometrically defined closed integral. -/
theorem closedWalk_hasSum (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) (b : HilbertBasis ℕ ℂ SphereL2) :
    HasSum (fun i => ⟪b i, walkOperator β L (b i)⟫_ℂ) (closedWalk β L) := by
  rw [closedWalk_trace β h L hn]
  refine (trace_other_basis _ (walkMatrix_class β h L hn) (b.repr.symm.trans fourier)).congr_fun
    fun i => ?_
  change _ = ⟪fourier (b.repr.symm (basis i)), walkMatrix β L (fourier (b.repr.symm (basis i)))⟫_ℂ
  have he : b.repr.symm (basis i) = b i := by
    rw [basis, ← b.repr_self i, b.repr.symm_apply_apply]
  rw [he, ← fourier_operator, fourier.inner_map_map]

/-- The limiting integral has the ordinary trace value, independently
of the coordinates chosen to compute it. -/
theorem closedWalk_trace_L2 (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) (b : HilbertBasis ℕ ℂ SphereL2) :
    Tendsto (fun s => walkIntegral β L (returnKernel s)) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i, ⟪b i, walkOperator β L (b i)⟫_ℂ)) := by
  rw [(closedWalk_hasSum β h L hn b).tsum_eq, closedWalk_trace β h L hn]
  exact closedWalk_limit β h L hn

end Pendulum.Spherical
