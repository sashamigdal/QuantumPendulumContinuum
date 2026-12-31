module

public import Spherical.SphereL2
public import Spherical.GeoSymm
public import Spherical.HarmonicPolyNorm
public import Spherical.CircleHarmonic

/-!
# Unitary transform for the uniform sphere

Distinct degrees are separated by the family of symmetric circle averages.
Within a single degree, rotations about the polar axis separate the slots.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

theorem average_mode (δ : ℝ) (i : ℕ) (x : Point) :
    average δ (mode i) x = (p i.sqrt δ : ℂ) * mode i x := by
  simp only [average_apply, mode_apply, harmonic_eq, integral_div, raw_average, mul_div_assoc]

theorem average_conj_mode (δ : ℝ) (i : ℕ) (x : Point) :
    average δ (star (mode i)) x = (p i.sqrt δ : ℂ) * conj (mode i x) := by
  rw [average_apply]
  change (∫ u, conj (mode i (neighbor x δ u)) ∂TangentFrame.direction) = _
  rw [integral_conj, ← average_apply, average_mode, map_mul, Complex.conj_ofReal]

theorem mode_perp (i l : ℕ) (h : i.sqrt ≠ l) (f : C(Point,ℂ))
    (hf : ∀ (δ : ℝ) (x : Point), average δ f x = (p l δ : ℂ) * f x) :
    (∫ x, conj (mode i x) * f x ∂uniform) = 0 := by
  obtain ⟨δ, hδ⟩ := separate_degree h
  have e := average_symmetric δ (star (mode i)) f
  simp only [hf, average_conj_mode, mul_assoc] at e
  change (∫ x, conj (mode i x) * ((p l δ : ℂ) * f x) ∂uniform) = _ at e
  simp_rw [mul_left_comm (conj (mode i _)) (p l δ : ℂ)] at e
  rw [integral_const_mul, integral_const_mul] at e
  exact (mul_eq_zero.mp (by rw [sub_mul, e, sub_self] :
    ((p l δ:ℂ) - (p i.sqrt δ:ℂ)) * (∫ x, conj (mode i x) * f x ∂uniform) = 0)).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hδ.symm))

theorem mode_orthogonal (i j : ℕ) (h : i ≠ j) :
    (∫ x, conj (mode i x) * mode j x ∂uniform) = 0 := by
  by_cases hd : i.sqrt = j.sqrt
  · exact mode_slot_orthogonal i j h hd
  · exact mode_perp i j.sqrt hd (mode j) (fun δ => average_mode δ j)

theorem mode_inner (i j : ℕ) :
    (∫ x, conj (mode i x) * mode j x ∂uniform) = if i = j then 1 else 0 := by
  split
  · subst j
    exact mode_unit mode_orthogonal i
  · exact mode_orthogonal i j ‹_›

theorem modes_orthonormal : Orthonormal ℂ (includeC ∘ mode) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Function.comp_apply, Function.comp_apply, includeC_inner, mode_inner]

def sphericalBasis : HilbertBasis ℕ ℂ SphereL2 := HilbertBasis.mk modes_orthonormal modes_total

theorem sphericalBasis_apply (i : ℕ) : sphericalBasis i = includeC (mode i) := by
  rw [sphericalBasis, HilbertBasis.coe_mk]; rfl

/-- The unitary takes a function to its complete sequence of spherical coefficients. -/
def fourier : SphereL2 ≃ₗᵢ[ℂ] Modes := sphericalBasis.repr

theorem fourier_mode (i : ℕ) : fourier (includeC (mode i)) = basis i := by
  rw [← sphericalBasis_apply, fourier, HilbertBasis.repr_self]
  rfl

theorem fourier_apply (f : SphereL2) (i : ℕ) :
    fourier f i = ⟪includeC (mode i), f⟫_ℂ := by
  rw [fourier, HilbertBasis.repr_apply_apply, sphericalBasis_apply]

theorem fourier_continuous_apply (f : C(Point,ℂ)) (i : ℕ) :
    fourier (includeC f) i = ∫ x, conj (mode i x) * f x ∂uniform := by
  rw [fourier_apply, includeC_inner]

end Pendulum.Spherical
