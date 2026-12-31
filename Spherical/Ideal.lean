module

public import Spherical.Modes

/-!
# Hilbert–Schmidt products in harmonic coordinates

Parseval and the exchange of the two nonnegative sums of squared matrix
entries give adjoint invariance. The left ideal bound follows on columns,
and adjoint invariance gives the right bound. The trace pairing is an
absolutely convergent series by Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset ContinuousLinearMap
open scoped InnerProductSpace

/-- The trace of the product, on the Hilbert–Schmidt ideal. -/
def form (A B : Op) : ℂ := ∑' i, ⟪basis i, A (B (basis i))⟫_ℂ

namespace HS

variable {A B C : Op}

private theorem column_le (X A : Op) (i : ℕ) :
    ‖(X * A) (basis i)‖^2 ≤ ‖X‖^2 * ‖A (basis i)‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm (A (basis i))) 2

theorem left (ha : HS A) (X : Op) : HS (X * A) := by
  unfold HS at *
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (column_le X A) (ha.mul_left _)

theorem leftBound (ha : HS A) (X : Op) : hsNorm (X * A) ≤ ‖X‖ * hsNorm A := by
  have h := ha.left X
  unfold HS at ha h
  have he := h.tsum_le_tsum (column_le X A) (ha.mul_left _)
  rw [ha.tsum_mul_left] at he
  unfold hsNorm
  exact (Real.sqrt_le_sqrt he).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    (norm_nonneg _)])

private theorem entries (ha : HS A) :
    Summable (Function.uncurry (fun i j => ‖A (basis i) j‖^2)) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => (parseval (A (basis i))).summable, ?_⟩
  simp only [(parseval _).tsum_eq]
  exact ha

private theorem row_norm (A : Op) (i : ℕ) :
    ‖ContinuousLinearMap.adjoint A (basis i)‖^2 = ∑' j, ‖A (basis j) i‖^2 := by
  rw [← (parseval _).tsum_eq]
  refine tsum_congr fun j => ?_
  have h := congrArg norm (adjoint_inner_left A (basis j) (basis i))
  have e : ‖ContinuousLinearMap.adjoint A (basis i) j‖ = ‖A (basis j) i‖ := by
    simpa [basis, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply] using h
  rw [e]

theorem adjoint (ha : HS A) : HS (ContinuousLinearMap.adjoint A) := by
  unfold HS
  simp_rw [row_norm]
  exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)|>.mp ha.entries.prod_symm).2

theorem adjoint_norm (ha : HS A) :
    hsNorm (ContinuousLinearMap.adjoint A) = hsNorm A := by
  unfold hsNorm
  simp_rw [row_norm]
  rw [ha.entries.tsum_comm]
  simp_rw [(parseval _).tsum_eq]

private theorem adj_mul (A B : Op) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
  adjoint_comp A B

theorem right (ha : HS A) (X : Op) : HS (A * X) := by
  have h := (ha.adjoint.left (ContinuousLinearMap.adjoint X)).adjoint
  rwa [← adj_mul, adjoint_adjoint] at h

theorem rightBound (ha : HS A) (X : Op) : hsNorm (A * X) ≤ hsNorm A * ‖X‖ := by
  rw [← (ha.right X).adjoint_norm, adj_mul, mul_comm]
  simpa only [ha.adjoint_norm, LinearIsometryEquiv.norm_map] using
    ha.adjoint.leftBound (ContinuousLinearMap.adjoint X)

private theorem partial_norm (ha : HS A) (n : ℕ) :
    Real.sqrt (∑ i ∈ range n, ‖A (basis i)‖^2) ≤ hsNorm A := by
  unfold HS at ha
  exact Real.sqrt_le_sqrt (ha.sum_le_tsum _ (fun _ _ => sq_nonneg _))

private theorem diagonal_sum (ha : HS A) (hb : HS B) (n : ℕ) :
    ∑ i ∈ range n, ‖⟪basis i, A (B (basis i))⟫_ℂ‖ ≤ hsNorm A * hsNorm B := by
  calc
    _ ≤ ∑ i ∈ range n, ‖ContinuousLinearMap.adjoint A (basis i)‖ * ‖B (basis i)‖ := by
      refine sum_le_sum (fun i _ => ?_)
      rw [← adjoint_inner_left]
      exact norm_inner_le_norm _ _
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      exact mul_le_mul ((ha.adjoint.partial_norm n).trans_eq ha.adjoint_norm) (hb.partial_norm n)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem summable_form (ha : HS A) (hb : HS B) :
    Summable (fun i => ⟪basis i, A (B (basis i))⟫_ℂ) :=
  (summable_of_sum_range_le (fun _ => norm_nonneg _) (ha.diagonal_sum hb)).of_norm

theorem schwarz (ha : HS A) (hb : HS B) : ‖form A B‖ ≤ hsNorm A * hsNorm B :=
  (norm_tsum_le_tsum_norm (ha.summable_form hb).norm).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (ha.diagonal_sum hb))

theorem subL (ha : HS A) (hb : HS B) (hc : HS C) :
    form (A-B) C = form A C - form B C := by
  unfold form
  rw [← (ha.summable_form hc).tsum_sub (hb.summable_form hc)]
  exact tsum_congr fun i => inner_sub_right _ _ _

theorem subR (ha : HS A) (hb : HS B) (hc : HS C) :
    form A (B-C) = form A B - form A C := by
  unfold form
  rw [← (ha.summable_form hb).tsum_sub (ha.summable_form hc)]
  exact tsum_congr fun i => by rw [sub_apply, map_sub, inner_sub_right]

end HS
end Pendulum.Spherical
