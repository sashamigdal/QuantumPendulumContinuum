module

public import Spherical.VertexLimit
public import Spherical.FieldTrace

/-!
# The join under a common shift of both polar fields

The shift cancels exactly in the endpoint phases. At odd separation
the two spare steps do depend on the shift. A commutator bound makes
their divided differences vanish in operator norm.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem forward_rotate (d z : ℝ) :
    vertexForward d z = rotate (generator 1) (fullStep d) z := by
  have h : generator z = z • generator 1 := by
    rw [generator, generator, ← Complex.coe_smul, smul_smul]
    congr 1
    simp [scale]
    ring
  rw [vertexForward, phase, phase, phase_neg, h, ← smul_neg, rotate]

private theorem forward_norm (d z : ℝ) : ‖vertexForward d z‖ ≤ 1 := by
  rw [forward_rotate]
  exact (rotate_norm (gen_skew _) _ _).trans (fullStep_norm d)

theorem forward_diff {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) (a b : ℝ) :
    ‖vertexForward d b - vertexForward d a‖ ≤ 2*d*‖b-a‖ := by
  rw [forward_rotate, forward_rotate, fullStep_eq_step _ hd]
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (rotate_deriv (generator 1) (step d) x).hasDerivWithinAt) ?_
    (Set.mem_univ a) (Set.mem_univ b)
  intro x _
  refine (rotate_norm (gen_skew _) _ _).trans ?_
  rw [generator, bracket_scale_left, norm_smul, show ‖scale 1‖ = 1/2 by simp [scale]]
  unfold bracket
  linarith [latitude_first d hd.1 hd.2]

private theorem join_diff {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) (m : ℕ) (a b c : ℝ) :
    ‖vertexJoin m d (a+c) (b+c) - vertexJoin m d a b‖ ≤ 4*d*‖c‖ := by
  have hp := hd.1
  simp only [vertexJoin, add_sub_add_right_eq_sub]
  split
  · rw [sub_self, norm_zero]
    positivity
  · let A := vertexForward d a
    let B := vertexForward d (-(b+c))
    let X := phase (a-b)
    have h₁ : ‖vertexForward d (a+c) - A‖ ≤ 2*d*‖c‖ := by
      simpa [A] using forward_diff hd a (a+c)
    have h₂ : ‖B - vertexForward d (-b)‖ ≤ 2*d*‖c‖ := by
      simpa only [B, show -(b+c) - -b = -c by ring, norm_neg] using forward_diff hd (-b) (-(b+c))
    refine (triangle _ (A*X*B) _).trans ?_
    rw [← sub_mul, ← sub_mul, ← mul_sub, show 4*d*‖c‖ = 2*d*‖c‖ + 2*d*‖c‖ by ring]
    refine add_le_add ?_ ?_
    · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (forward_norm _ _)).trans ?_)
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (phase_norm _).le).trans h₁)
    · have hX : ‖A*X‖ ≤ 1 := (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (phase_norm _).le).trans (forward_norm _ _))
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans h₂)

theorem join_slope_limit {δ c : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hc : Tendsto c atTop (𝓝[≠] 0))
    (m : ℕ → ℕ) (a b : ℕ → ℝ) :
    Strong (fun n => fieldSlope (fun z => vertexJoin (m n) (δ n) (a n+z) (b n+z)) (c n)) 0 := by
  apply Strong.of_norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hd.const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hp, hd.eventually_le_const (by positivity : 0 < Real.pi/4),
    (tendsto_nhdsWithin_iff.mp hc).2] with n hn hu hz
  rw [fieldSlope, add_zero, add_zero, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hz),
    mul_comm ‖c n‖]
  exact join_diff ⟨hn,hu⟩ _ _ _ _

end Pendulum.Spherical
