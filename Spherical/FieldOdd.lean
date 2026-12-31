module

public import Spherical.FieldEndpoint

/-!
# Polar response with spare steps at the second mark

At odd separation the second insertion is flanked by the last step
of the first arc and the first step of the second. These two steps
tend strongly to the identity, and their divided differences tend
to zero in norm, even for a varying field-independent insertion.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

def oddJoin (d a b : ℝ) (X : Op) := vertexForward d a * X * vertexForward d (-b)

private theorem odd_differentiable (d a b : ℝ) (X : Op) :
    DifferentiableAt ℝ (fun z : ℝ => oddJoin d (a+z) (b+z) X) 0 := by
  simp only [oddJoin, forward_rotate]
  exact (((rotate_deriv _ _ _).differentiableAt.comp 0 (differentiableAt_id.const_add a)).mul_const X).mul
    ((rotate_deriv _ _ _).differentiableAt.comp 0 (differentiableAt_id.const_add b).neg)

variable {δ a b c : ℕ → ℝ} {a₀ b₀ : ℝ}

private theorem forward_strong (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) :
    Strong (fun n => vertexForward (δ n) (a n)) 1 := by
  have h : Strong (fun n => fullStep (δ n)) 1 := by
    refine ⟨⟨1,.of_forall fun _ => fullStep_norm _⟩,fun v => ((step_mark _ hd).strong v).congr' ?_⟩
    filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n hn hu
    rw [fullStep_eq_step _ ⟨hn,hu⟩]
  have h₁ := Strong.of_norm (phase_continuous.continuousAt.tendsto.comp ha)
  have h₂ := Strong.of_norm (phase_continuous.continuousAt.tendsto.comp ha.neg)
  simpa only [mul_one,phase_cancel] using! (h₁.mul h).mul h₂

private theorem forward_slope (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hc : Tendsto c atTop (𝓝[≠] 0)) (p : ℕ → ℝ → ℝ)
    (he : ∀ n z, ‖p n z - p n 0‖ = ‖z‖) :
    Strong (fun n => fieldSlope (fun z => vertexForward (δ n) (p n z)) (c n)) 0 := by
  apply Strong.of_norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hd.const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4),
    (tendsto_nhdsWithin_iff.mp hc).2] with n hn hu hz
  rw [fieldSlope, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hz), mul_comm ‖c n‖,
    ← he n (c n)]
  exact forward_diff ⟨hn,hu⟩ _ _

private theorem odd_slope (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : Tendsto c atTop (𝓝[≠] 0)) {X : ℕ → Op} {U : Op} (hx : Strong X U) :
    Strong (fun n => fieldSlope (fun z => oddJoin (δ n) (a n+z) (b n+z) (X n)) (c n)) 0 := by
  let A := fun n z => vertexForward (δ n) (a n+z)
  let B := fun n z => vertexForward (δ n) (-(b n+z))
  have h₁ := forward_slope hd hp hc (fun n z => a n+z) (by simp)
  have h₂ := forward_slope hd hp hc (fun n z => -(b n+z)) (by
    intro n z
    rw [add_zero, show -(b n+z) - -b n = -z by ring, norm_neg])
  have h₃ := forward_strong hd hp (ha.add (tendsto_const_nhds (x := (0:ℝ))))
  have h₄ := forward_strong hd hp (hb.add (tendsto_nhdsWithin_iff.mp hc).1).neg
  have h := (((h₁.mul hx).mul h₄).add ((h₃.mul hx).mul h₂))
  rw [zero_mul, zero_mul, mul_zero, add_zero] at h
  have he (n : ℕ) : fieldSlope (fun z => oddJoin (δ n) (a n+z) (b n+z) (X n)) (c n) =
      fieldSlope (A n) (c n) * X n * B n (c n) + A n 0 * X n * fieldSlope (B n) (c n) := by
    simp only [fieldSlope, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub,
      sub_add_sub_cancel]
    rfl
  simp_rw [he]
  exact h

/-- The odd-separation version of `endpoint_field_deriv_limit`.
Both spare steps vary with the common field. -/
theorem odd_endpoint_field_deriv_limit {r s : ℕ → ℕ} {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((s n:ℝ)*(δ n)^2)) atTop (𝓝 u))
    {X Y : ℕ → Op} {U V : Op} (hx : Strong X U) (hy : Strong Y V) :
    Tendsto (fun n => deriv (fun z : ℝ =>
      diagonalTrace (pair (δ n) (a n+z) ^ r n * oddJoin (δ n) (a n+z) (b n+z) (X n) *
        pair (δ n) (b n+z) ^ s n * Y n)) 0)
      atTop (𝓝 (fieldTraceResponse a₀ b₀ t u U V)) := by
  simp only [mul_assoc]
  refine deriv_limit_of_moving_slopes ?_ ?_
  · filter_upwards [hp, hd.eventually_le_const (by positivity : 0 < Real.pi/4),
      (pairs_grow ht hd hr).eventually (eventually_ge_atTop 16),
      (pairs_grow hu hd hs).eventually (eventually_ge_atTop 16)] with n hn h hn₁ hn₂
    exact pair_trace_differentiable ⟨hn,h⟩ hn₁ hn₂ (a n) (b n)
      (odd_differentiable _ _ _ _) (Y n)
  · intro c hc
    have hj {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) :
        Strong (fun n => oddJoin (δ n) (a n+z n) (b n+z n) (X n)) U := by
      simpa only [mul_one, one_mul] using!
        ((forward_strong hd hp (ha.add hz)).mul hx).mul (forward_strong hd hp (hb.add hz).neg)
    exact arc_trace_slope_limit (X := fun n z => oddJoin (δ n) (a n+z) (b n+z) (X n))
      ht hu hd hp ha hb hr hs hc (hj tendsto_const_nhds) (hj (tendsto_nhdsWithin_iff.mp hc).1)
      (odd_slope hd hp ha hb hc hx) hy

end Pendulum.Spherical
