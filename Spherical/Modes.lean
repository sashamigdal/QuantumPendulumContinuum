module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Pendulum

/-!
# Harmonic coordinates and finite sections of the Hilbert–Schmidt norm

The mode with index i has degree ⌊√i⌋. Degrees below L therefore occupy
exactly the first L² coordinates. All operators act on the infinite complex
Hilbert space, even when only a finite set of columns is being tested.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset ContinuousLinearMap
open scoped lp InnerProductSpace

abbrev Modes := ℓ²(ℕ, ℂ)
abbrev Op := Modes →L[ℂ] Modes

def basis (i : ℕ) : Modes := lp.single 2 i 1

@[simp] theorem basis_norm (i : ℕ) : ‖basis i‖ = 1 := by
  rw [basis, lp.norm_single (by norm_num), norm_one]

instance : Nontrivial Modes :=
  ⟨basis 0, 0, fun he => by simpa [he] using basis_norm 0⟩

theorem parseval (v : Modes) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  simpa using lp.hasSum_norm (by simp) v

theorem diag_mul_le (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) (v : Modes) (i : ℕ) :
    ‖(f i.sqrt : ℂ) * v i‖ ≤ ‖v i‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _)

/-- A real multiplier on each full harmonic degree. -/
def diag (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) : Op :=
  let A : Modes →ₗ[ℂ] Modes :=
    { toFun := fun v => ⟨fun i => (f i.sqrt : ℂ) * v i,
        v.memℓp.norm.mono (diag_mul_le f hf v)⟩
      map_add' := by
        intro v w
        apply lp.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        apply lp.ext
        funext i
        exact mul_left_comm _ c _ }
  A.mkContinuous 1 fun v => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (diag_mul_le f hf v)

theorem diag_apply (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) (v : Modes) (i : ℕ) :
    diag f hf v i = (f i.sqrt : ℂ) * v i := rfl

theorem diag_norm (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) : ‖diag f hf‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (diag_mul_le f hf v)

/-- Keep the first L² coordinates. -/
def lowModes (L : ℕ) : Op :=
  diag (fun l => if l < L then 1 else 0) (by intro l; split <;> simp)

theorem lowModes_norm (L : ℕ) : ‖lowModes L‖ ≤ 1 := diag_norm _ _

theorem lowModes_apply (L : ℕ) (v : Modes) (i : ℕ) :
    lowModes L v i = if i < L * L then v i else 0 := by
  simp only [lowModes, diag_apply, Nat.sqrt_lt]; split <;> simp

theorem lowModes_sq (L : ℕ) (v : Modes) :
    ‖lowModes L v‖^2 = ∑ i ∈ range (L*L), ‖v i‖^2 := by
  apply (parseval _).unique
  convert hasSum_sum_of_ne_finset_zero (s := range (L*L)) (f := fun i => ‖lowModes L v i‖^2)
    (by intro i hi; simp [lowModes_apply, show ¬ i < L * L by simpa using hi]) using 1
  exact sum_congr rfl fun i hi => by rw [lowModes_apply, ite_eq_left (mem_range.mp hi)]
  infer_instance

/-- Hilbert–Schmidt membership in the standard harmonic basis. -/
def HS (A : Op) : Prop := Summable fun i => ‖A (basis i)‖^2

def hsNorm (A : Op) : ℝ := Real.sqrt (∑' i, ‖A (basis i)‖^2)

def columns (n : ℕ) (A : Op) : PiLp 2 (fun _ : Fin n => Modes) :=
  WithLp.toLp 2 fun i => A (basis i)

def sectionNorm (n : ℕ) (A : Op) : ℝ := ‖columns n A‖

theorem sectionNorm_sq (n : ℕ) (A : Op) :
    sectionNorm n A ^ 2 = ∑ i ∈ range n, ‖A (basis i)‖^2 := by
  rw [sectionNorm, PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem sectionNorm_nonneg (n : ℕ) (A : Op) : 0 ≤ sectionNorm n A := norm_nonneg _

theorem sectionNorm_add (n : ℕ) (A B : Op) :
    sectionNorm n (A+B) ≤ sectionNorm n A + sectionNorm n B := by
  exact norm_add_le (columns n A) (columns n B)

theorem sectionNorm_smul (n : ℕ) (A : Op) {c : ℝ} (hc : 0 ≤ c) :
    sectionNorm n ((c:ℂ) • A) = c * sectionNorm n A := by
  change ‖(c:ℂ) • columns n A‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  rfl

theorem sectionNorm_left (n : ℕ) {A : Op} (hA : ‖A‖ ≤ 1) (B : Op) :
    sectionNorm n (A * B) ≤ sectionNorm n B := by
  apply le_of_sq_le_sq _ (sectionNorm_nonneg _ _)
  rw [sectionNorm_sq, sectionNorm_sq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (contraction hA (B (basis i))) _

private theorem row_bound (n : ℕ) {A : Op} (hA : ‖A‖ ≤ 1) (i : ℕ) :
    ∑ j ∈ range n, ‖A (basis j) i‖^2 ≤ 1 := by
  have ha : ‖adjoint A‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hb : ‖(adjoint A) (basis i)‖ ≤ 1 := (contraction ha _).trans (basis_norm i).le
  have he (j : ℕ) : ‖A (basis j) i‖ = ‖(adjoint A) (basis i) j‖ := by
    have h := congrArg norm (adjoint_inner_left A (basis j) (basis i))
    simpa [basis, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply] using h.symm
  simp_rw [he]
  have h : ∑ j ∈ range n, ‖adjoint A (basis i) j‖^2 ≤ ‖adjoint A (basis i)‖^2 := by
    simpa using lp.sum_rpow_le_norm_rpow (by simp) (adjoint A (basis i)) (range n)
  exact h.trans (pow_le_one₀ (norm_nonneg _) hb)

/-- Bessel's inequality on each of the first L² rows. -/
theorem sectionNorm_low (n L : ℕ) {A : Op} (hA : ‖A‖ ≤ 1) :
    sectionNorm n (lowModes L * A) ≤ L := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sectionNorm_sq]
  change ∑ i ∈ range n, ‖lowModes L (A (basis i))‖^2 ≤ _
  simp_rw [lowModes_sq]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => row_bound n hA i)).trans (by simp [sq])

theorem hs_of_sections {A : Op} {M : ℝ} (h : ∀ n, sectionNorm n A ≤ M) :
    HS A ∧ hsNorm A ≤ M := by
  have hb (n : ℕ) : ∑ i ∈ range n, ‖A (basis i)‖^2 ≤ M^2 :=
    (sectionNorm_sq n A).symm.le.trans (pow_le_pow_left₀ (sectionNorm_nonneg _ _) (h n) _)
  exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hb,
    (Real.sqrt_le_iff.mpr ⟨(sectionNorm_nonneg 0 A).trans (h 0),
      Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hb⟩)⟩

end Pendulum.Spherical
