module

public import Spherical.AverageL2
public import Spherical.WalkMatrix

/-!
# The weighted walk on L²

Every finite word of bounded Borel vertex multipliers and fixed-angle
steps acts by the corresponding iterated integral. No minimum number of
steps is needed for this operator statement.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

theorem walkMatrix_apply_ae_of_rep (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (f : SphereL2) {u : Point → ℂ} (hu : ⇑f =ᵐ[uniform] u) :
    ⇑(fourier.symm (walkMatrix β L (fourier f))) =ᵐ[uniform] walkFun β L u := by
  induction L with
  | nil =>
    change ⇑(fourier.symm (fourier f)) =ᵐ[uniform] u
    rw [fourier.symm_apply_apply]
    exact hu
  | cons a L ih =>
    let v := fourier.symm (walkMatrix β L (fourier f))
    have e : fourier.symm (walkMatrix β (a :: L) (fourier f)) =
        a.multiplier (transport β v) := by
      apply fourier.injective
      rw [fourier.apply_symm_apply, ← Weight.matrix_apply, fourier_transport]
      unfold v
      rw [fourier.apply_symm_apply]
      rfl
    rw [e]
    filter_upwards [a.multiplier_ae (transport β v), transport_ae_of_rep β h v ih]
      with x hx hy
    rw [hx, hy]
    rfl

theorem walkMatrix_apply_ae (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (f : SphereL2) :
    ⇑(fourier.symm (walkMatrix β L (fourier f))) =ᵐ[uniform] walkFun β L f :=
  walkMatrix_apply_ae_of_rep β h L f (Filter.EventuallyEq.refl _ _)

end Pendulum.Spherical
