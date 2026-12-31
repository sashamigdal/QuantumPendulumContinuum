module

public import Spherical.Oblique

/-!
# Cyclicity for the finite spherical trace

Each string of at least six multipliers alternating with spherical steps
splits into two Hilbert–Schmidt factors. Their matrix entries give an
absolutely summable double series, so the order of summation can be
exchanged. This permits a cyclic change of the initial vertex.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open scoped InnerProductSpace

def diagonalTrace (A : Op) : ℂ := ∑' i, ⟪basis i, A (basis i)⟫_ℂ

/-- Trace class through its Hilbert–Schmidt factorization. -/
def TraceClass (A : Op) : Prop := ∃ B C : Op, HS B ∧ HS C ∧ A = B * C

theorem TraceClass.summable {A : Op} (ha : TraceClass A) :
    Summable fun i => ⟪basis i, A (basis i)⟫_ℂ := by
  obtain ⟨B,C,hb,hc,rfl⟩ := ha
  exact hb.summable_form hc

theorem TraceClass.left {A : Op} (ha : TraceClass A) (X : Op) : TraceClass (X*A) := by
  obtain ⟨B,C,hb,hc,rfl⟩ := ha
  exact ⟨X*B, C, hb.left X, hc, (mul_assoc _ _ _).symm⟩

theorem TraceClass.right {A : Op} (ha : TraceClass A) (X : Op) : TraceClass (A*X) := by
  obtain ⟨B,C,hb,hc,rfl⟩ := ha
  exact ⟨B, C*X, hb, hc.right X, mul_assoc _ _ _⟩

private theorem trace_double (A B : Op) :
    diagonalTrace (A*B) = ∑' i, ∑' j, B (basis i) j * A (basis j) i := by
  apply tsum_congr
  intro i
  change ⟪basis i, A (B (basis i))⟫_ℂ = _
  rw [← adjoint_inner_left, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  have h := adjoint_inner_left A (basis j) (basis i)
  simp only [basis, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply,
    map_one, one_mul, mul_one] at h
  rw [RCLike.inner_apply]
  exact congrArg (B (basis i) j * ·) h

theorem HS.cyclic {A B : Op} (ha : HS A) (hb : HS B) :
    diagonalTrace (A*B) = diagonalTrace (B*A) := by
  have hs : Summable (Function.uncurry (fun i j => B (basis i) j * A (basis j) i)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hb.entries.add ha.entries.prod_symm)
    rintro ⟨i,j⟩
    simp only [Function.uncurry_apply_pair, Prod.swap_prod_mk, norm_mul]
    nlinarith [sq_nonneg (‖B (basis i) j‖ - ‖A (basis j) i‖)]
  rw [trace_double, trace_double, ← hs.tsum_comm]
  exact tsum_congr fun j => tsum_congr fun i => mul_comm _ _

theorem TraceClass.cyclic {A : Op} (ha : TraceClass A) (X : Op) :
    diagonalTrace (X*A) = diagonalTrace (A*X) := by
  obtain ⟨B,C,hb,hc,rfl⟩ := ha
  rw [← mul_assoc, (hb.left X).cyclic hc, ← mul_assoc, (hc.right X).cyclic hb, mul_assoc]

/-- Ordered multipliers with a spherical step after each vertex. -/
def matrixWord (β : ℝ) : List Op → Op
  | [] => 1
  | X :: XS => X * fullStep β * matrixWord β XS

theorem matrixWord_append (β : ℝ) (L M : List Op) :
    matrixWord β (L ++ M) = matrixWord β L * matrixWord β M := by
  induction L with
  | nil => simp [matrixWord]
  | cons X L ih => simp only [List.cons_append, matrixWord, ih, mul_assoc]

theorem matrixWord_hs (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Op) (hL : 3 ≤ L.length) :
    HS (matrixWord β L) := by
  match L with
  | X :: Y :: Z :: M =>
    simpa only [matrixWord, mul_assoc] using (fullStep_hs β h X Y Z).right (matrixWord β M)
  | [] | [_] | [_,_] => simp at hL

theorem matrixWord_class (β : ℝ) (h : 0 < β ∧ β < Real.pi) (L : List Op) (hL : 6 ≤ L.length) :
    TraceClass (matrixWord β L) :=
  ⟨_, _, matrixWord_hs β h (L.take 3) (by simp; omega),
    matrixWord_hs β h (L.drop 3) (by simp; omega), by rw [← matrixWord_append, List.take_append_drop]⟩

end Pendulum.Spherical
