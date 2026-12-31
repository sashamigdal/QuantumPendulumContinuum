module

public import Spherical.Block
public import Mathlib.Topology.Sequences

/-!
# Uniform comparison of one pair with two free steps

A failure of uniformity on a bounded field interval would require
angles tending to zero, since both operators are contractions. Taking
a convergent subsequence of the fields then contradicts the strong
defect estimate with its eventual operator-norm bound.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem pair_comparison_uniform (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ b : ℝ, 0 < δ → δ ≤ Real.pi/4 → |b| ≤ B →
      ‖pair δ b - step δ ^ 2‖ ≤ C * δ^2 := by
  by_contra! h
  choose δ b hp _ hb hbad using fun n : ℕ =>
    h (2 * ((n:ℝ)+1)^2) (by positivity)
  have hd : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hp n).le) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h₂ : ‖pair (δ n) (b n) - step (δ n)^2‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [pair_norm (δ n) (b n), power_bound (step_norm (δ n)) 2])
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow]
    linarith [hbad n]
  obtain ⟨b₀,_,φ,hφ,hb'⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
    (x := b) (fun n => abs_le.mp (hb n))
  obtain ⟨C,_,hC⟩ := comparison (hd.comp hφ.tendsto_atTop)
    (Eventually.of_forall (fun n => hp (φ n))) hb'
  have hφ' : Tendsto (fun n => (φ n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hφ.tendsto_atTop
  obtain ⟨n,hn,hn'⟩ := (hC.and (hφ'.eventually (eventually_ge_atTop C))).exists
  exact (hbad (φ n)).not_ge (hn.trans (mul_le_mul_of_nonneg_right
    (hn'.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (φ n)])) (sq_nonneg _)))

end Pendulum.Spherical
