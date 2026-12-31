module

public import Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert–Schmidt class on the harmonic modes

The columns of a Hilbert–Schmidt operator form a square summable sequence
of vectors. This gives the triangle and Cauchy–Schwarz inequalities. The
adjoint has the same norm by exchanging two sums of nonnegative terms.
The result is the structure `Pendulum.Calculus` on the space of modes,
with the cutoff on degrees at least L and the trace pairing Tr(AB).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical
open Finset ContinuousLinearMap Filter Topology
open scoped lp InnerProductSpace ENNReal

theorem hsNorm_nonneg (A : Op) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_sq {A : Op} (_h : HS A) : hsNorm A ^ 2 = ∑' i, ‖A (basis i)‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

theorem cols_mem (A : Op) (h : HS A) : Memℓp (fun i => A (basis i)) 2 := by
  refine (memℓp_gen_iff (by norm_num)).mpr ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  exact h

/-- The sequence of columns of a Hilbert–Schmidt operator. -/
def cols (A : Op) (h : HS A) : lp (fun _ : ℕ => Modes) 2 :=
  ⟨fun i => A (basis i), cols_mem A h⟩

theorem cols_apply (A : Op) (h : HS A) (i : ℕ) : cols A h i = A (basis i) := rfl

theorem norm_cols (A : Op) (h : HS A) : ‖cols A h‖ = hsNorm A := by
  have h1 : HasSum (fun i => ‖A (basis i)‖ ^ 2) (‖cols A h‖ ^ 2) := by
    simpa [cols_apply] using lp.hasSum_norm (by simp) (cols A h)
  rw [hsNorm, h1.tsum_eq, Real.sqrt_sq (norm_nonneg _)]

theorem hs_sub {A B : Op} (hA : HS A) (hB : HS B) : HS (A - B) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((hA.mul_left 2).add (hB.mul_left 2))
  have h := norm_sub_le (A (basis i)) (B (basis i))
  change ‖A (basis i) - B (basis i)‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (A (basis i) - B (basis i)), norm_nonneg (A (basis i)),
    norm_nonneg (B (basis i)), sq_nonneg (‖A (basis i)‖ - ‖B (basis i)‖)]

theorem hs_neg {X : Op} (h : HS X) : HS (-X) := by
  refine h.congr fun i => ?_
  change ‖X (basis i)‖ ^ 2 = ‖-(X (basis i))‖ ^ 2
  rw [norm_neg]

theorem hsNorm_neg (X : Op) : hsNorm (-X) = hsNorm X := by
  unfold hsNorm
  congr 2
  funext i
  change ‖-(X (basis i))‖ ^ 2 = _
  rw [norm_neg]

theorem cols_sub {A B : Op} (hA : HS A) (hB : HS B) :
    cols (A - B) (hs_sub hA hB) = cols A hA - cols B hB :=
  lp.ext (funext fun _ => rfl)

theorem hsNorm_sub_le {A B : Op} (hA : HS A) (hB : HS B) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [← norm_cols _ (hs_sub hA hB), ← norm_cols _ hA, ← norm_cols _ hB, cols_sub]
  exact norm_sub_le _ _

theorem hs_left {A : Op} (hA : HS A) (X : Op) : HS (X * A) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hA.mul_left (‖X‖ ^ 2))
  change ‖X (A (basis i))‖ ^ 2 ≤ _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2

theorem hsNorm_left {A : Op} (hA : HS A) (X : Op) : hsNorm (X * A) ≤ ‖X‖ * hsNorm A := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))
  rw [hsNorm_sq (hs_left hA X), mul_pow, hsNorm_sq hA, ← tsum_mul_left]
  refine (hs_left hA X).tsum_le_tsum (fun i => ?_) (hA.mul_left _)
  change ‖X (A (basis i))‖ ^ 2 ≤ _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2

theorem coord_adjoint (A : Op) (i j : ℕ) : ‖(adjoint A) (basis j) i‖ = ‖A (basis i) j‖ := by
  have h := congrArg norm (adjoint_inner_left A (basis i) (basis j))
  simpa [basis, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply] using h

theorem hs_adjoint_aux {A : Op} (hA : HS A) (N : ℕ) :
    ∑ j ∈ range N, ‖adjoint A (basis j)‖ ^ 2 ≤ ∑' i, ‖A (basis i)‖ ^ 2 := by
  have h1 : ∀ j, HasSum (fun i => ‖adjoint A (basis j) i‖ ^ 2) (‖adjoint A (basis j)‖ ^ 2) :=
    fun j => parseval _
  have h2 := hasSum_sum (s := range N) fun j _ => h1 j
  rw [← h2.tsum_eq]
  refine h2.summable.tsum_le_tsum (fun i => ?_) hA
  simp_rw [coord_adjoint]
  simpa using lp.sum_rpow_le_norm_rpow (by simp) (A (basis i)) (range N)

theorem hs_adjoint {A : Op} (hA : HS A) : HS (adjoint A) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (hs_adjoint_aux hA)

theorem hsNorm_adjoint_le {A : Op} (hA : HS A) : hsNorm (adjoint A) ≤ hsNorm A :=
  Real.sqrt_le_sqrt (Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) (hs_adjoint_aux hA))

theorem adjoint_mul_adjoint (A X : Op) : adjoint (adjoint X * adjoint A) = A * X := by
  rw [ContinuousLinearMap.mul_def, adjoint_comp, adjoint_adjoint, adjoint_adjoint,
    ContinuousLinearMap.mul_def]

theorem hs_right {A : Op} (hA : HS A) (X : Op) : HS (A * X) := by
  have h := hs_adjoint (hs_left (hs_adjoint hA) (adjoint X))
  rwa [adjoint_mul_adjoint] at h

theorem hsNorm_right {A : Op} (hA : HS A) (X : Op) : hsNorm (A * X) ≤ hsNorm A * ‖X‖ := by
  have h1 := hsNorm_adjoint_le (hs_left (hs_adjoint hA) (adjoint X))
  rw [adjoint_mul_adjoint] at h1
  have h2 := hsNorm_left (hs_adjoint hA) (adjoint X)
  rw [LinearIsometryEquiv.norm_map] at h2
  have h3 := mul_le_mul_of_nonneg_left (hsNorm_adjoint_le hA) (norm_nonneg X)
  linarith

/-! ### The cutoff -/

theorem lowModes_basis (L i : ℕ) : lowModes L (basis i) = if i < L * L then basis i else 0 := by
  apply lp.ext
  funext j
  rw [lowModes_apply, basis_apply]
  by_cases h : i < L * L
  · rw [ite_eq_left h, basis_apply]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left (hj ▸ h)]
    · simp [hj]
  · rw [ite_eq_right h]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_right (hj ▸ h)]
      rfl
    · simp [hj]

theorem highModes_basis (L i : ℕ) : highModes L (basis i) = if i < L * L then 0 else basis i := by
  change basis i - lowModes L (basis i) = _
  rw [lowModes_basis]
  split_ifs <;> simp

theorem low_add_high (L : ℕ) : lowModes L + highModes L = 1 := by
  rw [highModes]
  abel

theorem hsNorm_low_le (A : Op) (L : ℕ) :
    hsNorm (A * lowModes L) ≤ ∑ i ∈ range (L * L), ‖A (basis i)‖ := by
  have e : ∀ i, ‖(A * lowModes L) (basis i)‖ ^ 2 =
      if i ∈ range (L * L) then ‖A (basis i)‖ ^ 2 else 0 := fun i => by
    change ‖A (lowModes L (basis i))‖ ^ 2 = _
    rw [lowModes_basis]
    simp only [mem_range]
    split_ifs <;> simp
  have e2 : (∑' i, if i ∈ range (L * L) then ‖A (basis i)‖ ^ 2 else 0) =
      ∑ i ∈ range (L * L), ‖A (basis i)‖ ^ 2 := by
    rw [tsum_eq_sum (s := range (L * L)) fun i hi => ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
  rw [hsNorm, tsum_congr e, e2]
  refine (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)]

theorem hs_low (A : Op) (L : ℕ) : HS (A * lowModes L) := by
  refine summable_of_ne_finset_zero (s := range (L * L)) fun i hi => ?_
  change ‖A (lowModes L (basis i))‖ ^ 2 = 0
  rw [lowModes_basis, ite_eq_right (by simpa using hi)]
  simp

theorem hs_split {A B : Op} (hA : HS A) (hB : HS B) (L : ℕ) :
    hsNorm (A - B) ≤ (∑ i ∈ range (L * L), ‖A (basis i) - B (basis i)‖) +
      hsNorm (A * highModes L) + hsNorm (B * highModes L) := by
  have hC := hs_sub hA hB
  have e : A - B = (A - B) * lowModes L - (-((A - B) * highModes L)) := by
    rw [sub_neg_eq_add, ← mul_add, low_add_high, mul_one]
  have h1 := hsNorm_sub_le (hs_low (A - B) L) (hs_neg (hs_right hC (highModes L)))
  rw [← e] at h1
  have h2 := hsNorm_low_le (A - B) L
  have h3 : hsNorm (-((A - B) * highModes L)) ≤
      hsNorm (A * highModes L) + hsNorm (B * highModes L) := by
    rw [hsNorm_neg, sub_mul]
    exact hsNorm_sub_le (hs_right hA _) (hs_right hB _)
  have h4 : ∑ i ∈ range (L * L), ‖(A - B) (basis i)‖ =
      ∑ i ∈ range (L * L), ‖A (basis i) - B (basis i)‖ := rfl
  linarith

theorem hs_vanish {A : Op} (hA : HS A) :
    Tendsto (fun L => hsNorm (A * highModes L)) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun i => ‖A (basis i)‖ ^ 2
  have e : ∀ L, hsNorm (A * highModes L) = Real.sqrt (∑' k, f (k + L * L)) := by
    intro L
    have hg : ∀ i, ‖(A * highModes L) (basis i)‖ ^ 2 = if i < L * L then 0 else f i :=
      fun i => by
        change ‖A (highModes L (basis i))‖ ^ 2 = _
        rw [highModes_basis]
        split_ifs <;> simp [f]
    have hs : Summable fun i => ‖(A * highModes L) (basis i)‖ ^ 2 := hs_right hA _
    rw [hsNorm, ← Summable.sum_add_tsum_nat_add (L * L) hs]
    congr 1
    have z : ∑ i ∈ range (L * L), ‖(A * highModes L) (basis i)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hg, ite_eq_left (mem_range.mp hi)]
    rw [z, zero_add]
    exact tsum_congr fun k => by rw [hg, ite_eq_right (by omega)]
  have h1 : Tendsto (fun L : ℕ => ∑' k, f (k + L * L)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add f).comp (tendsto_atTop_mono (fun L => Nat.le_mul_self L) tendsto_id)
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun L => (e L).symm

/-! ### The trace pairing -/

/-- The trace pairing Tr(AB) in the harmonic basis. -/
def trForm (A B : Op) : ℂ := ∑' i, (A (B (basis i))) i

theorem trForm_eq_inner {A B : Op} (hA : HS A) (hB : HS B) :
    trForm A B = ⟪cols (adjoint A) (hs_adjoint hA), cols B hB⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [cols_apply, cols_apply, adjoint_inner_left]
  exact coord_eq_inner _ _

theorem trForm_subL {A B C : Op} (hA : HS A) (hB : HS B) (hC : HS C) :
    trForm (A - B) C = trForm A C - trForm B C := by
  rw [trForm_eq_inner (hs_sub hA hB) hC, trForm_eq_inner hA hC, trForm_eq_inner hB hC,
    ← inner_sub_left]
  congr 1
  apply lp.ext
  funext i
  change adjoint (A - B) (basis i) = adjoint A (basis i) - adjoint B (basis i)
  rw [map_sub]
  rfl

theorem trForm_subR {A B C : Op} (hA : HS A) (hB : HS B) (hC : HS C) :
    trForm A (B - C) = trForm A B - trForm A C := by
  rw [trForm_eq_inner hA (hs_sub hB hC), trForm_eq_inner hA hB, trForm_eq_inner hA hC,
    ← inner_sub_right, cols_sub]

theorem trForm_schwarz {A B : Op} (hA : HS A) (hB : HS B) :
    ‖trForm A B‖ ≤ hsNorm A * hsNorm B := by
  rw [trForm_eq_inner hA hB]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_cols, norm_cols]
  exact mul_le_mul_of_nonneg_right (hsNorm_adjoint_le hA) (hsNorm_nonneg _)

/-- The Hilbert–Schmidt class, its norm, the harmonic basis, the cutoff on the
degrees at least L and the trace pairing on the space of harmonic modes. -/
def sphereCalc : Calculus Modes where
  S := HS
  size := hsNorm
  e := basis
  Q := highModes
  count := fun L => L * L
  form := trForm
  pos := hsNorm_nonneg
  cut := highModes_norm
  closedSub := hs_sub
  left := hs_left
  right := hs_right
  leftBound := hsNorm_left
  rightBound := hsNorm_right
  split := hs_split
  vanish := hs_vanish
  subL := trForm_subL
  subR := trForm_subR
  schwarz := trForm_schwarz

end Pendulum.Sphere
