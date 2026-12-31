module

public import Spherical.FieldJoin

/-!
# Polar response with two marked operators

The insertion at the second mark lies between the two heat operators.
The insertion at the initial mark closes the trace on the right.
The source differentiates both arcs while leaving the two operators
fixed. No commutation with the heat operators or the phases is needed.

For finite arcs, differentiability in the operator norm alone does not
give differentiability of the trace. Divide the untouched arc into
two pieces converging in Hilbert–Schmidt norm. The resulting trace is
continuous against the divided difference of the differentiated arc.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

variable {d : ℝ} {j : ℕ}

private theorem fixed_field_bound (hd : 0 < d ∧ d ≤ Real.pi/4) (hj : 4 ≤ j) (a : ℝ) :
    HS (pair d a ^ j) ∧ hsNorm (pair d a ^ j) ≤ 1 + 3 / (j * (gap * d^2) / 7) :=
  pair_smoothing d hd.1 hd.2 (phase_norm _).le (phase_norm _).le hj

private theorem fixed_field_class (hd : 0 < d ∧ d ≤ Real.pi/4) (hj : 8 ≤ j) (a : ℝ) :
    TraceClass (pair d a ^ j) := by
  refine ⟨_,_,(fixed_field_bound hd (show 4 ≤ j-4 by omega) a).1,
    (fixed_field_bound hd (show 4 ≤ 4 by omega) a).1,?_⟩
  rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ j)]

private theorem fixed_field_hs (hd : 0 < d ∧ d ≤ Real.pi/4) (hj : 8 ≤ j)
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => hsNorm (pair d (a n) ^ j - pair d b ^ j)) atTop (𝓝 0) := by
  have hc := (pair_field_deriv d b).continuousAt.tendsto.comp ha
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp (hc.pow (j-4))).mul_const
    (1 + 3 / ((4:ℕ) * (gap * d^2) / 7))
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp (hc.pow 4)).const_mul
    (hsNorm (pair d b ^ (j-4)))
  have hh := h₁.add h₂
  rw [zero_mul, mul_zero, zero_add] at hh
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hh
  let A := pair d (a n)
  let B := pair d b
  have hA := fixed_field_bound hd (show 4 ≤ 4 by omega) (a n)
  have hB := (fixed_field_bound hd (show 4 ≤ j-4 by omega) b).1
  have h := ((hA.1.left (A^(j-4)-B^(j-4))).sub_estimate (hB.right (B^4-A^4))).2
  have he : (A^(j-4)-B^(j-4))*A^4-B^(j-4)*(B^4-A^4) = A^j - B^j := by
    rw [sub_mul, mul_sub, sub_sub_sub_cancel_right, ← pow_add, ← pow_add,
      Nat.sub_add_cancel (by omega : 4 ≤ j)]
  change hsNorm ((A^(j-4)-B^(j-4))*A^4-B^(j-4)*(B^4-A^4)) ≤ _ at h
  rw [he] at h
  refine h.trans (add_le_add ((hA.1.leftBound _).trans
    (mul_le_mul_of_nonneg_left hA.2 (norm_nonneg _))) ?_)
  have hr := hB.rightBound (B^4-A^4)
  rw [norm_sub_rev (B^4) (A^4)] at hr
  exact hr
private theorem fixed_field_trace (hd : 0 < d ∧ d ≤ Real.pi/4) (hj : 16 ≤ j)
    {a : ℝ → ℝ} {b : ℝ} (ha : Tendsto a (𝓝[≠] 0) (𝓝 b))
    {X : ℝ → Op} {V : Op} (hx : Tendsto X (𝓝[≠] 0) (𝓝 V)) :
    Tendsto (fun z => diagonalTrace (pair d (a z) ^ j * X z)) (𝓝[≠] 0)
      (𝓝 (diagonalTrace (pair d b ^ j * V))) := by
  rw [tendsto_iff_seq_tendsto]
  intro c hc
  have h := weak_insertion_limit
    (A := fun n => pair d (a (c n)) ^ (j-8)) (B := fun n => pair d (a (c n)) ^ 8)
    (X := fun _ => 1) (U := 1)
    (.of_forall fun _ => (fixed_field_bound hd (by omega) _).1)
    (.of_forall fun _ => fixed_field_bound hd (by omega) _)
    (fixed_field_bound hd (by omega) b).1 (fixed_field_bound hd (by omega) b).1
    (fixed_field_hs hd (show 8 ≤ j-8 by omega) (ha.comp hc))
    (fixed_field_hs hd (show 8 ≤ 8 by omega) (ha.comp hc))
    (.of_forall fun _ => le_rfl) (fun _ _ => tendsto_const_nhds)
    (Strong.of_norm (hx.comp hc))
  simpa only [mul_one, ← pow_add, Nat.sub_add_cancel (by omega : 8 ≤ j)] using! h

private theorem fixed_field_pow (d a : ℝ) (r : ℕ) :
    DifferentiableAt ℝ (fun z : ℝ => pair d (a+z) ^ r) 0 := by
  have hp : DifferentiableAt ℝ (fun z : ℝ => pair d (a+z)) 0 :=
    (pair_field_deriv _ _).differentiableAt.comp _ (differentiableAt_id.const_add a)
  exact hp.pow _

private theorem slope_limit {F : ℝ → Op} (h : DifferentiableAt ℝ F 0) :
    Tendsto (fieldSlope F) (𝓝[≠] 0) (𝓝 (deriv F 0)) := by
  simpa only [zero_add] using! h.hasDerivAt.tendsto_slope_zero

/-- The cutoffs ensure that each half of the untouched arc has enough
steps for the Hilbert–Schmidt estimate. They hold eventually on any
two positive-time arcs. -/
theorem pair_trace_differentiable {r s : ℕ} (hd : 0 < d ∧ d ≤ Real.pi/4)
    (hr : 16 ≤ r) (hs : 16 ≤ s) (a b : ℝ)
    {X : ℝ → Op} (hx : DifferentiableAt ℝ X 0) (Y : Op) :
    DifferentiableAt ℝ (fun z : ℝ =>
      diagonalTrace (pair d (a+z) ^ r * (X z * (pair d (b+z) ^ s * Y)))) 0 := by
  let A := fun z => pair d (a+z) ^ r
  let B := fun z => pair d (b+z) ^ s
  have ha := fixed_field_pow d a r
  have hb := fixed_field_pow d b s
  have h₁ := fixed_field_trace hd hs
    ((tendsto_const_nhds (x := b)).add nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := Y)).mul
      ((slope_limit ha).mul (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))
  have h₂ := fixed_field_trace hd hr (tendsto_const_nhds (x := a+0))
    ((slope_limit hx).mul ((hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const Y))
  have h₃ := fixed_field_trace hd hr (tendsto_const_nhds (x := a+0))
    ((tendsto_const_nhds (x := X 0)).mul ((slope_limit hb).mul_const Y))
  have h := (h₁.add h₂).add h₃
  have hh : HasDerivAt
      (fun z : ℝ => diagonalTrace (A z * (X z * (B z * Y))))
      (diagonalTrace (B 0 * (Y * (deriv A 0 * X 0))) +
       diagonalTrace (A 0 * (deriv X 0 * (B 0 * Y))) +
       diagonalTrace (A 0 * (X 0 * (deriv B 0 * Y)))) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine h.congr' (.of_forall fun z => ?_)
    simp only [zero_add]
    exact (field_trace_increment A X B Y z (fixed_field_class hd (by omega : 8 ≤ r) _)
      (fixed_field_class hd (by omega : 8 ≤ s) _)).symm
  exact hh.differentiableAt

private def count (t : ℝ) (n : ℕ) := ⌊t / (2 * mesh n ^ 2)⌋₊

private theorem count_clock {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => 2 * ((count t n:ℝ) * mesh n ^ 2)) atTop (𝓝 t) :=
  (floor_clock mesh_limit mesh_pos ht).congr' (.of_forall fun n => by dsimp [count]; ring)

/-- In the trace of two heat operators with arbitrary fixed bounded
insertions, the common field derivative is the sum of the two time
integrals specified by `rotorResponse_apply`. -/
theorem endpoint_field_deriv (X Y : Op) (a b : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    HasDerivAt (fun z : ℝ => diagonalTrace (rotor (a+z) t * X * rotor (b+z) u * Y))
      (fieldTraceResponse a b t u X Y) 0 := by
  let f := fun n (z : ℝ) => diagonalTrace (pair (mesh n) (a+z) ^ count t n * X *
    pair (mesh n) (b+z) ^ count u n * Y)
  apply hasDerivAt_of_moving_slopes (f := f)
  · intro z
    exact pair_insertion_limit ht hu mesh_limit mesh_pos
      (tendsto_const_nhds (x := a+z)) (tendsto_const_nhds (x := b+z))
      (count_clock ht.le) (count_clock hu.le)
      ⟨_,.of_forall fun _ => le_rfl⟩ (fun _ _ => tendsto_const_nhds)
      (fun _ => tendsto_const_nhds)
  · intro k hk c hc
    have hx : Strong (fun _ => X) X := Strong.of_norm tendsto_const_nhds
    have hy : Strong (fun _ => Y) Y := Strong.of_norm tendsto_const_nhds
    simp only [f, mul_assoc]
    refine arc_trace_slope_limit (X := fun _ _ => X) (Y := fun _ => Y)
      (r := count t ∘ k) (s := count u ∘ k) ht hu (mesh_limit.comp hk)
      (hk.eventually mesh_pos) (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
      ((count_clock ht.le).comp hk) ((count_clock hu.le).comp hk) hc hx hx ?_ hy
    simp only [fieldSlope, sub_self, smul_zero]
    exact Strong.of_norm tendsto_const_nhds

variable {δ a b : ℕ → ℝ} {r s : ℕ → ℕ} {a₀ b₀ t u : ℝ}
  (ht : 0 < t) (hu : 0 < u) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
  (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
  (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t))
  (hs : Tendsto (fun n => 2 * ((s n:ℝ)*(δ n)^2)) atTop (𝓝 u))

include ht hu hd hp ha hb hr hs

/-- The finite derivative converges to the derivative of the limiting
trace. The two inserted operators may vary with the mesh. -/
theorem endpoint_field_deriv_limit {X Y : ℕ → Op} {U V : Op}
    (hx : Strong X U) (hy : Strong Y V) :
    Tendsto (fun n => deriv (fun z : ℝ =>
      diagonalTrace (pair (δ n) (a n+z) ^ r n * X n * pair (δ n) (b n+z) ^ s n * Y n)) 0)
      atTop (𝓝 (fieldTraceResponse a₀ b₀ t u U V)) := by
  simp only [mul_assoc]
  refine deriv_limit_of_moving_slopes ?_ ?_
  · filter_upwards [hp, hd.eventually_le_const (by positivity : 0 < Real.pi/4),
      (pairs_grow ht hd hr).eventually (eventually_ge_atTop 16),
      (pairs_grow hu hd hs).eventually (eventually_ge_atTop 16)] with n hn h hn₁ hn₂
    exact pair_trace_differentiable ⟨hn,h⟩ hn₁ hn₂ (a n) (b n)
      (differentiableAt_const (X n)) (Y n)
  · intro c hc
    refine arc_trace_slope_limit (X := fun n _ => X n) ht hu hd hp ha hb hr hs hc hx hx ?_ hy
    simp only [fieldSlope, sub_self, smul_zero]
    exact Strong.of_norm tendsto_const_nhds

end Pendulum.Spherical
