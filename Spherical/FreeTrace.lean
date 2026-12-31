module

public import Spherical.Cyclic
public import Spherical.Trace
public import Spherical.Commutator

/-!
# Total mass of the closed spherical walks

Group the absolutely convergent free trace by degrees. This gives the
Legendre series with multiplicities even for odd lengths, when individual
terms can have either sign. At even lengths the degree-zero contribution
alone guarantees at least unit mass.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset Filter ContinuousLinearMap
open scoped InnerProductSpace

theorem matrixWord_one (β : ℝ) (N : ℕ) :
    matrixWord β (List.replicate N 1) = fullStep β ^ N := by
  induction N with
  | zero => simp [matrixWord]
  | succ N ih => rw [List.replicate_succ, matrixWord, ih, one_mul, pow_succ']

theorem fullStep_pow_apply (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (x : Modes) (i : ℕ) :
    (fullStep β ^ N) x i = ((p i.sqrt β ^ N : ℝ) : ℂ) * x i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, fullStep_apply _ h, ih,
      pow_succ', Complex.ofReal_mul, mul_assoc]

private theorem diag_fullStep (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N i : ℕ) :
    ⟪basis i, (fullStep β ^ N) (basis i)⟫_ℂ = ((p i.sqrt β ^ N : ℝ) : ℂ) := by
  rw [basis_inner, fullStep_pow_apply _ h]
  simp [basis]

private theorem summable_columns (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    Summable (fun i : ℕ => p i.sqrt β ^ N) := by
  have hT := matrixWord_class β h (List.replicate N 1) (by simpa)
  rw [matrixWord_one] at hT
  exact Complex.summable_ofReal.mp (hT.summable.congr (diag_fullStep β h N))

private theorem group_by_degree (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n^2), f i.sqrt = ∑ l ∈ range n, (2*(l:ℝ)+1) * f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring, sum_range_add, ih, sum_range_succ _ n]
    congr 1
    calc
      _ = ∑ _i ∈ range (2*n+1), f n := by
        refine sum_congr rfl fun i hi => ?_
        rw [sq, Nat.sqrt_add_eq n (by have := mem_range.mp hi; omega)]
      _ = _ := by simp

theorem fullStep_summable (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    Summable (fun l : ℕ => (2 * (l:ℝ) + 1) * p l β ^ N) := by
  have hc := (summable_columns β h N hn).norm
  apply Summable.of_norm
  apply summable_of_sum_range_le (fun _ => norm_nonneg _)
    (c := ∑' i : ℕ, ‖p i.sqrt β ^ N‖)
  intro n
  have he := hc.sum_le_tsum (range (n^2)) (fun _ _ => norm_nonneg _)
  rw [group_by_degree (fun l => ‖p l β ^ N‖)] at he
  have hh (l : ℕ) : ‖2*(l:ℝ)+1‖ = 2*(l:ℝ)+1 := Real.norm_of_nonneg (by positivity)
  simpa only [norm_mul, hh] using he

/-- The trace of the unweighted N-step walk at any interior angle. -/
theorem fullStep_trace (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    diagonalTrace (fullStep β ^ N) =
      ((∑' l : ℕ, (2 * (l:ℝ) + 1) * p l β ^ N : ℝ) : ℂ) := by
  have hc := (summable_columns β h N hn).hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  simp only [Function.comp_def, group_by_degree (fun l => p l β ^ N)] at hc
  have he := tendsto_nhds_unique hc (fullStep_summable β h N hn).hasSum.tendsto_sum_nat
  rw [← he, Complex.ofReal_tsum]
  exact tsum_congr (diag_fullStep β h N)

theorem fullStep_trace_ge_one (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ)
    (hn : 6 ≤ N) (he : Even N) : 1 ≤ (diagonalTrace (fullStep β ^ N)).re := by
  rw [fullStep_trace β h N hn, Complex.ofReal_re]
  have hp (l : ℕ) : 0 ≤ (2*(l:ℝ)+1) * p l β ^ N :=
    mul_nonneg (by positivity) (he.pow_nonneg _)
  simpa using (fullStep_summable β h N hn).le_tsum 0 (fun l _ => hp l)

end Pendulum.Spherical
