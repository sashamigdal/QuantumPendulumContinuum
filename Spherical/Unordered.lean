module

public import Spherical.PathProbability

/-!
# Unordered pairs of marks

A pair i < j has separation m = j − i. Cyclic invariance lets us
move i to zero before taking the expectation. There are N − m pairs
of separation m. Averaging that count with the count for N − m gives
N/2 when the two orientations have the same expectation. Each diagonal
mark is counted once.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset MeasureTheory

private theorem count_separations (N : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range N, ∑ j ∈ Ico (i+1) N, f (j-i)) =
      ∑ m ∈ Ico 1 N, (↑(N-m) : ℂ) * f m := by
  calc
    _ = ∑ m ∈ Ico 1 N, ∑ _i ∈ range (N-m), f m := by
      rw [sum_sigma',sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.2-p.1,p.1⟩) (fun p _ => ⟨p.2,p.2+p.1⟩) ?_ ?_ ?_ ?_
        (fun _ _ => rfl)
      · rintro ⟨i,j⟩ hij
        simp only [mem_sigma,mem_range,mem_Ico] at *
        omega
      · rintro ⟨m,i⟩ hmi
        simp only [mem_sigma,mem_range,mem_Ico] at *
        omega
      · rintro ⟨i,j⟩ hij
        simp only [mem_sigma,mem_range,mem_Ico] at hij
        change (⟨i,i+(j-i)⟩ : Σ _ : ℕ, ℕ) = ⟨i,j⟩
        rw [Nat.add_sub_of_le (by omega)]
      · rintro ⟨m,i⟩ _
        change (⟨i+m-i,i⟩ : Σ _ : ℕ, ℕ) = ⟨m,i⟩
        rw [Nat.add_sub_cancel_left]
    _ = _ := by simp [nsmul_eq_mul]

private theorem symmetric_separations (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ m, 0 < m → m < N → f (N-m) = f m) :
    (∑ i ∈ range N, ∑ j ∈ Ico (i+1) N, f (j-i)) =
      (N:ℂ)/2 * ∑ m ∈ Ico 1 N, f m := by
  rw [count_separations]
  have hr : (∑ m ∈ Ico 1 N, (↑(N-m) : ℂ) * f m) = ∑ m ∈ Ico 1 N, (m:ℂ)*f m := by
    calc
      _ = ∑ m ∈ Ico 1 N, (↑(N-m) : ℂ) * f (N-m) := by
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨hl,hu⟩ := mem_Ico.mp hm
        rw [hf m hl hu]
      _ = _ := by
        simpa using sum_Ico_reflect (fun m => (m:ℂ)*f m) 1 (show N ≤ N+1 by omega)
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul]
  nth_rw 2 [hr]
  rw [← sum_add_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [Nat.cast_sub (mem_Ico.mp hm).2.le]
  ring

variable {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N)

private theorem shift_expectation (k : ℕ) (G : C(Polygon N,ℂ)) :
    (∫ X, G (shiftPath N k X) ∂closedPathProbability β hb N hs he) =
      ∫ X, G X ∂closedPathProbability β hb N hs he := by
  have hp := closedPathProbability_cyclic β hb N hs he k
  rw [← integral_map hp.measurable.aemeasurable G.continuous.aestronglyMeasurable, hp.map_eq]

/-- The expected sum over all unordered distinct pairs. -/
theorem unordered_average (F : ℕ → C(Polygon N,ℂ))
    (hsym : ∀ m, 0 < m → m < N →
      (∫ X, F (N-m) X ∂closedPathProbability β hb N hs he) =
        ∫ X, F m X ∂closedPathProbability β hb N hs he) :
    (∫ X, (∑ i ∈ range N, ∑ j ∈ Ico (i+1) N, F (j-i) (shiftPath N (N-i) X))
      ∂closedPathProbability β hb N hs he) =
      (N:ℂ)/2 * ∑ m ∈ Ico 1 N, ∫ X, F m X ∂closedPathProbability β hb N hs he := by
  refine Eq.trans ?_ (symmetric_separations N _ hsym)
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · exact sum_congr rfl fun j _ => shift_expectation hb hs he (N-i) (F (j-i))
    · intro j _
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

/-- The expected sum over the N coincident marks. -/
theorem diagonal_average (G : C(Polygon N,ℂ)) :
    (∫ X, (∑ i ∈ range N, G (shiftPath N (N-i) X)) ∂closedPathProbability β hb N hs he) =
      (N:ℂ) * ∫ X, G X ∂closedPathProbability β hb N hs he := by
  rw [integral_finsetSum]
  · simp_rw [shift_expectation hb hs he]
    simp [nsmul_eq_mul]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

end Pendulum.Spherical
