module

public import Spherical.Multiplication
public import Spherical.Phase

/-!
# Height and phase as multiplication operators

The Jacobi matrix acts by multiplication by the first Cartesian
coordinate. The complete exponential series then identifies the
phase at every real field strength.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open NormedSpace

local instance : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
local instance : NormedAlgebra ℚ C(Point,ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ C(Point,ℂ)

abbrev transformC : C(Point,ℂ) →L[ℂ] Modes :=
  fourier.toContinuousLinearEquiv.toContinuousLinearMap.comp includeC

theorem transformC_mode (i : ℕ) : transformC (mode i) = basis i := fourier_mode i

theorem transformC_dense : DenseRange transformC :=
  fourier.surjective.denseRange.comp includeC_dense fourier.continuous

theorem matrix_ext {A B : Op} (h : ∀ i, A (basis i) = B (basis i)) : A = B := by
  have e : A.comp transformC = B.comp transformC := by
    apply ContinuousLinearMap.ext_on dense_modes
    rintro _ ⟨i, rfl⟩
    change A (transformC (mode i)) = B (transformC (mode i))
    rw [transformC_mode, h]
  exact ContinuousLinearMap.ext fun x =>
    congrFun (transformC_dense.equalizer A.continuous B.continuous
      (congrArg DFunLike.coe e)) x

theorem latitude_matrix : (Weight.ofC Zfun).matrix = latitude := by
  apply matrix_ext
  intro i
  rw [latitude_basis, ← fourier_mode i, Weight.matrix_ofC]
  by_cases h : ∃ j, up j = i
  · obtain ⟨j,rfl⟩ := h
    rw [fourier_mode, lower_basis_up, mode_height_up]
    simp only [map_add, map_smul, fourier_mode, add_comm]
  · rw [fourier_mode, lower_basis_edge i h, mode_height_edge i h, zero_add]
    simp only [map_smul, fourier_mode]

theorem fourier_height (f : C(Point,ℂ)) :
    fourier (includeC (Zfun * f)) = latitude (fourier (includeC f)) := by
  rw [← latitude_matrix, Weight.matrix_ofC]

def phaseFun (b : ℝ) : C(Point,ℂ) := exp (scale b • Zfun)

theorem phaseFun_apply (b : ℝ) (x : Point) :
    phaseFun b x = Complex.exp (scale b * height x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (show Continuous (fun f : C(Point,ℂ) => f x) by fun_prop) (scale b • Zfun)

private theorem transform_power (b : ℝ) (f : C(Point,ℂ)) (n : ℕ) :
    transformC ((scale b • Zfun)^n * f) = (generator b ^ n) (transformC f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, smul_mul_assoc, map_smul, pow_succ']
    change scale b • fourier (includeC (Zfun * _)) = _
    rw [fourier_height]
    change scale b • latitude (transformC _) = _
    rw [ih]
    rfl

theorem fourier_phase (b : ℝ) (f : C(Point,ℂ)) :
    fourier (includeC (phaseFun b * f)) = phase b (fourier (includeC f)) := by
  let R : C(Point,ℂ) →L[ℂ] Modes := transformC.comp (ContinuousLinearMap.mul ℂ _ f)
  let E : Op →L[ℂ] Modes := ContinuousLinearMap.apply ℂ Modes (transformC f)
  have hR := R.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (scale b • Zfun))
  have hE := E.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (generator b))
  have eq (n : ℕ) : R ((n.factorial : ℂ)⁻¹ • (scale b • Zfun)^n) =
      E ((n.factorial : ℂ)⁻¹ • (generator b)^n) := by
    rw [map_smul, map_smul]
    congr 1
    change transformC (f * _) = _
    rw [mul_comm, transform_power]
    rfl
  rw [mul_comm]
  exact (hR.congr_fun (fun n => (eq n).symm)).unique hE

theorem phase_matrix (b : ℝ) : (Weight.ofC (phaseFun b)).matrix = phase b := by
  apply matrix_ext
  intro i
  rw [← fourier_mode i, Weight.matrix_ofC, fourier_phase]

end Pendulum.Spherical
