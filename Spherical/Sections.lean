module

public import Spherical.Modes
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Splitting a Hilbert–Schmidt difference into low modes and two tails
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset

theorem low_basis (L i : ℕ) :
    lowModes L (basis i) = if i < L*L then basis i else 0 := by
  apply lp.ext
  funext j
  rw [lowModes_apply]
  by_cases h : j = i
  · subst j; split <;> rfl
  · simp only [basis, lp.single_apply_ne _ _ _ h, ite_self]
    split <;> simp [lp.single_apply_ne _ _ _ h]

theorem sectionNorm_le {A : Op} (hA : HS A) (n : ℕ) :
    sectionNorm n A ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  rw [sectionNorm_sq]
  exact Summable.sum_le_tsum (range n) (fun _ _ => sq_nonneg _) hA

theorem HS.sub_estimate {A B : Op} (hA : HS A) (hB : HS B) :
    HS (A-B) ∧ hsNorm (A-B) ≤ hsNorm A + hsNorm B := by
  apply hs_of_sections
  intro n
  have h : sectionNorm n (-B) = sectionNorm n B := norm_neg (columns n B)
  rw [sub_eq_add_neg]
  refine (sectionNorm_add _ _ _).trans ?_
  rw [h]
  exact add_le_add (sectionNorm_le hA n) (sectionNorm_le hB n)

theorem HS.closedSub {A B : Op} (hA : HS A) (hB : HS B) : HS (A-B) :=
  (hA.sub_estimate hB).1

theorem HS.truncated (A : Op) (L : ℕ) :
    HS (A * lowModes L) ∧ hsNorm (A * lowModes L) ≤
      ∑ i ∈ range (L*L), ‖A (basis i)‖ := by
  apply hs_of_sections
  intro n
  apply le_of_sq_le_sq _ (by positivity)
  rw [sectionNorm_sq]
  apply le_trans _ (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))
  change ∑ i ∈ range n, ‖A (lowModes L (basis i))‖^2 ≤ _
  simp only [low_basis, apply_ite A, map_zero, apply_ite (fun x : Modes => ‖x‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  exact fun i hi => mem_range.mpr (mem_filter.mp hi).2

theorem HS.tail {A : Op} (hA : HS A) (L : ℕ) : HS (A * (1 - lowModes L)) := by
  rw [mul_sub, mul_one]
  exact hA.closedSub (HS.truncated A L).1

theorem HS.split {A B : Op} (hA : HS A) (hB : HS B) (L : ℕ) :
    hsNorm (A-B) ≤ (∑ i ∈ range (L*L), ‖A (basis i) - B (basis i)‖) +
      hsNorm (A * (1 - lowModes L)) + hsNorm (B * (1 - lowModes L)) := by
  have hl := HS.truncated (A-B) L
  have ht := (hB.tail L).sub_estimate (hA.tail L)
  have he : (A-B) * lowModes L - (B * (1 - lowModes L) - A * (1 - lowModes L)) = A-B := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one]
    abel
  have hh := (hl.1.sub_estimate ht.1).2
  rw [he] at hh
  refine hh.trans ((add_le_add hl.2 ht.2).trans ?_)
  rw [add_comm (hsNorm (B * _)), ← add_assoc]
  exact le_rfl

theorem HS.vanish {A : Op} (hA : HS A) :
    Tendsto (fun L => hsNorm (A * (1 - lowModes L))) atTop (𝓝 0) := by
  let f (L i : ℕ) := ‖(A * (1 - lowModes L)) (basis i)‖^2
  have he (L i : ℕ) : f L i = if i < L*L then 0 else ‖A (basis i)‖^2 := by
    change ‖A (basis i - lowModes L (basis i))‖^2 = _
    rw [low_basis]; split <;> simp
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hA
    (by
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with L hL
      rw [he, ite_eq_left (show i < L*L by nlinarith)])
    (by
      filter_upwards with L i
      rw [he, Real.norm_eq_abs]
      split <;> simp)
  simpa [hsNorm, f] using h.sqrt

end Pendulum.Spherical
