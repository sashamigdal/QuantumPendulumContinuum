module

public import Spherical.Low
public import Mathlib.Analysis.Complex.Circle

/-!
# Separating the angular and azimuthal frequencies
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology
open scoped ComplexConjugate

theorem separate_degree {l k : ℕ} (h : l ≠ k) : ∃ δ : ℝ, p l δ ≠ p k δ := by
  by_contra! he
  have hf := p_generator l
  simp_rw [he] at hf
  have H := tendsto_nhds_unique hf (p_generator k)
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (l:ℝ) < k := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  · have hh : (k:ℝ) < l := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem unit_circle_mul (u : Circle) : (u:ℂ) * conj (u:ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private theorem separate_lt {a b : ℕ} (h : a < b) :
    ∃ u : Circle, (u:ℂ)^a ≠ (u:ℂ)^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
  let u := Circle.exp (Real.pi / (k+1:ℝ))
  have he : (u:ℂ)^(k+1) = -1 := by
    rw [← Circle.coe_pow, show u = _ from rfl, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_succ,
      mul_div_cancel₀ _ (by positivity), Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨u, ?_⟩
  rw [Nat.add_assoc, pow_add, he]
  intro hu
  have hh : (1:ℂ) = -1 := mul_left_cancel₀
    (pow_ne_zero a (Circle.coe_ne_zero u)) (by rw [mul_one]; exact hu)
  norm_num at hh

theorem separate_power {a b : ℕ} (h : a ≠ b) :
    ∃ u : Circle, (u:ℂ)^a ≠ (u:ℂ)^b := by
  rcases lt_or_gt_of_ne h with h|h
  · exact separate_lt h
  · obtain ⟨u,hu⟩ := separate_lt h
    exact ⟨u, Ne.symm hu⟩

end Pendulum.Spherical
