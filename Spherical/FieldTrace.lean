module

public import Spherical.FieldArc
public import Spherical.WeakInsertion

/-!
# Divided differences of the closed two-arc trace

When one factor is differentiated the other arc still has positive
limiting time. Splitting that untouched arc into two halves supplies
both Hilbert–Schmidt factors of the trace estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {δ a b c : ℕ → ℝ} {a₀ b₀ t u : ℝ} {r s : ℕ → ℕ}

private theorem half_pair_clock (hd : Tendsto δ atTop (𝓝 0))
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => 2 * (((r n / 2 : ℕ):ℝ)*(δ n)^2)) atTop (𝓝 (t/2)) ∧
    Tendsto (fun n => 2 * (((r n-r n / 2 : ℕ):ℝ)*(δ n)^2)) atTop (𝓝 (t/2)) := by
  have hl := hr.div_const 2
  have hs := hl.sub (hd.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  have h : Tendsto (fun n => 2 * (((r n / 2 : ℕ):ℝ)*(δ n)^2)) atTop (𝓝 (t/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hl ?_ ?_
    · filter_upwards with n
      have hh : (r n:ℝ) ≤ 2*((r n/2 : ℕ):ℝ)+1 := by exact_mod_cast (show r n ≤ 2*(r n/2)+1 by omega)
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (δ n))]
    · filter_upwards with n
      have hh : 2*((r n/2 : ℕ):ℝ) ≤ (r n:ℝ) := by exact_mod_cast (show 2*(r n/2) ≤ r n by omega)
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (δ n))]
  refine ⟨h, ?_⟩
  have h' := hr.sub h
  rw [show t - t/2 = t/2 by ring] at h'
  exact h'.congr' (.of_forall fun n => by dsimp only; rw [Nat.cast_sub (by omega : r n/2 ≤ r n)]; ring)

private theorem arc_class (ht : 0 < t)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t)) (a : ℕ → ℝ) :
    ∀ᶠ n in atTop, TraceClass (pair (δ n) (a n) ^ r n) := by
  have ⟨h₁,h₂⟩ := half_pair_clock hd hr
  filter_upwards [pair_smooth (half_pos ht) hd hp a h₁, pair_smooth (half_pos ht) hd hp a h₂]
    with n h g
  refine ⟨_,_,(h (r n/2) (by omega)).1, (g (r n - r n/2) (by omega)).1, ?_⟩
  rw [← pow_add, show r n/2 + (r n-r n/2) = r n by omega]

/-- Test a positive-time arc against any bounded strongly convergent insertion. -/
theorem arc_trace_limit (ht : 0 < t)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀))
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    {X : ℕ → Op} {U : Op} (hx : Strong X U) :
    Tendsto (fun n => diagonalTrace (pair (δ n) (a n) ^ r n * X n)) atTop
      (𝓝 (diagonalTrace (rotor a₀ t * U))) := by
  have ⟨h₁,h₂⟩ := half_pair_clock hd hr
  obtain ⟨C,hC⟩ := hx.bound
  have h := pair_insertion_limit (half_pos ht) (half_pos ht) hd hp ha ha h₁ h₂
    (X := fun _ => 1) (U := 1) (Y := X)
    ⟨‖(1:Op)‖+C, hC.mono fun _ hn => add_le_add le_rfl hn⟩
    (fun _ _ => tendsto_const_nhds) hx.point
  simp only [mul_one, ← pow_add, show ∀ n, r n/2 + (r n-r n/2) = r n by intro n; omega,
    ← rotor_add _ (half_pos ht).le (half_pos ht).le, add_halves] at h
  exact h

private theorem trace_sub {A B : Op} (ha : TraceClass A) (hb : TraceClass B) :
    diagonalTrace (A-B) = diagonalTrace A - diagonalTrace B := by
  unfold diagonalTrace
  rw [← ha.summable.tsum_sub hb.summable]
  exact tsum_congr fun i => inner_sub_right _ _ _

private theorem trace_scale (A : Op) (s : ℝ) : diagonalTrace (s • A) = s • diagonalTrace A := by
  rw [← Complex.coe_smul, Complex.real_smul, diagonalTrace, diagonalTrace]
  simp only [smul_apply, inner_smul_right, tsum_mul_left]

theorem field_trace_increment (A X B : ℝ → Op) (Y : Op) (z : ℝ)
    (ha : TraceClass (A 0)) (hb : TraceClass (B z)) :
    z⁻¹ • (diagonalTrace (A z * (X z * (B z * Y))) - diagonalTrace (A 0 * (X 0 * (B 0 * Y)))) =
      diagonalTrace (B z * (Y * (fieldSlope A z * X z))) +
      diagonalTrace (A 0 * (fieldSlope X z * (B z * Y))) +
      diagonalTrace (A 0 * (X 0 * (fieldSlope B z * Y))) := by
  have he := (hb.right Y).cyclic (fieldSlope A z * X z)
  rw [mul_assoc (B z)] at he
  rw [← he, fieldSlope, fieldSlope, fieldSlope, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    sub_mul, sub_mul, sub_mul, mul_sub, sub_mul, mul_sub, mul_sub,
    trace_scale, trace_scale, trace_scale]
  have h₁ := (hb.right Y).left (A z * X z)
  have h₂ := (hb.right Y).left (A 0 * X z)
  have h₃ := ha.right (X z * (B z * Y))
  have h₄ := ha.right (X 0 * (B z * Y))
  have h₅ := ha.right (X 0 * (B 0 * Y))
  rw [trace_sub h₁ h₂, trace_sub h₃ h₄, trace_sub h₄ h₅, mul_assoc, mul_assoc,
    ← smul_add, ← smul_add, sub_add_sub_cancel, sub_add_sub_cancel]

/-- The two response terms, each with one untouched positive-time arc.
X is the phase at the second mark, Y the phase at the initial mark. -/
def fieldTraceResponse (a b t u : ℝ) (X Y : Op) : ℂ :=
  diagonalTrace (rotor b u * (Y * (rotorResponse a t * X))) +
  diagonalTrace (rotor a t * (X * (rotorResponse b u * Y)))

theorem arc_trace_slope_limit (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((s n:ℝ)*(δ n)^2)) atTop (𝓝 u))
    {X : ℕ → ℝ → Op} {Y : ℕ → Op} {U V : Op}
    (hc : Tendsto c atTop (𝓝[≠] 0))
    (hx : Strong (fun n => X n 0) U) (hxc : Strong (fun n => X n (c n)) U)
    (hxd : Strong (fun n => fieldSlope (X n) (c n)) 0) (hy : Strong Y V) :
    let f := fun n z => diagonalTrace (pair (δ n) (a n+z) ^ r n *
      (X n z * (pair (δ n) (b n+z) ^ s n * Y n)))
    Tendsto (fun n => (c n)⁻¹ • (f n (c n) - f n 0)) atTop
      (𝓝 (fieldTraceResponse a₀ b₀ t u U V)) := by
  have hr' : Tendsto (fun n => (r n:ℝ)*(2*(δ n)^2)) atTop (𝓝 t) :=
    hr.congr' (.of_forall fun n => by ring)
  have hs' : Tendsto (fun n => (s n:ℝ)*(2*(δ n)^2)) atTop (𝓝 u) :=
    hs.congr' (.of_forall fun n => by ring)
  have hbc := hb.add (tendsto_nhdsWithin_iff.mp hc).1
  rw [add_zero] at hbc
  have h₁ := arc_trace_limit hu hd hp hbc hs
    (hy.mul ((arcSlope_strong ht.le hd hp ha hr' hc).mul hxc))
  have h₂ := arc_trace_limit ht hd hp ha hr
    (hxd.mul ((pairPowerStrong hu.le hd hp hbc hs').mul hy))
  have h₃ := arc_trace_limit ht hd hp ha hr
    (hx.mul ((arcSlope_strong hu.le hd hp hb hs' hc).mul hy))
  have h := (h₁.add h₂).add h₃
  rw [zero_mul, mul_zero, show diagonalTrace 0 = 0 by simp [diagonalTrace], add_zero] at h
  refine h.congr' ?_
  filter_upwards [arc_class ht hd hp hr a, arc_class hu hd hp hs (fun n => b n+c n)] with n hn hn'
  have ht' : TraceClass (pair (δ n) (a n+0) ^ r n) := by rwa [add_zero]
  simpa only [add_zero] using (field_trace_increment (fun z => pair (δ n) (a n+z) ^ r n) (X n)
    (fun z => pair (δ n) (b n+z) ^ s n) (Y n) (c n) ht' hn').symm

/-- Recover the derivative of the limit from simultaneous divided
differences. The subsequence may depend on the increments. -/
theorem hasDerivAt_of_moving_slopes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ → E} {g : ℝ → E} {D : E} (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hs : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ c : ℕ → ℝ, Tendsto c atTop (𝓝[≠] 0) →
      Tendsto (fun n => (c n)⁻¹ • (f (k n) (c n) - f (k n) 0)) atTop (𝓝 D)) :
    HasDerivAt g D 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_seq_tendsto]
  intro c hc
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have h (i : ℕ) : ∃ j : ℕ, i ≤ j ∧
      dist ((c i)⁻¹ • (f j (c i) - f j 0)) ((c i)⁻¹ • (g (c i) - g 0)) < e i := by
    have hx := ((ht (c i)).sub (ht 0)).const_smul (c i)⁻¹
    exact ((eventually_ge_atTop i).and (Metric.tendsto_nhds.mp hx (e i)
      (by unfold e; positivity))).exists
  choose k hk he using h
  simp only [Function.comp_def, zero_add]
  exact (hs k (tendsto_atTop_mono hk tendsto_id) c hc).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (he i).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Conversely, if the finite integrals are differentiable, no rate of
convergence of the finite difference quotients is needed. -/
theorem deriv_limit_of_moving_slopes {f : ℕ → ℝ → ℂ} {D : ℂ}
    (hf : ∀ᶠ n in atTop, DifferentiableAt ℝ (f n) 0)
    (hs : ∀ c : ℕ → ℝ, Tendsto c atTop (𝓝[≠] 0) →
      Tendsto (fun n => (c n)⁻¹ • (f n (c n) - f n 0)) atTop (𝓝 D)) :
    Tendsto (fun n => deriv (f n) 0) atTop (𝓝 D) := by
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have h (i : ℕ) : ∃ z : ℝ, z ≠ 0 ∧ ‖z‖ < e i ∧
      (DifferentiableAt ℝ (f i) 0 → dist (z⁻¹ • (f i z - f i 0)) (deriv (f i) 0) < e i) := by
    have hp : 0 < e i := by unfold e; positivity
    have hz : ∀ᶠ z in 𝓝[≠] (0:ℝ), z ≠ 0 ∧ ‖z‖ < e i :=
      by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hp)] with z hn hb
        exact ⟨hn, by simpa [Metric.mem_ball] using hb⟩
    by_cases h' : DifferentiableAt ℝ (f i) 0
    · have hu := h'.hasDerivAt.tendsto_slope_zero
      simp only [zero_add] at hu
      obtain ⟨z,⟨h₁,h₂⟩,h₃⟩ := (hz.and (Metric.tendsto_nhds.mp hu (e i) hp)).exists
      exact ⟨z,h₁,h₂,fun _ => h₃⟩
    · obtain ⟨z,h₁,h₂⟩ := hz.exists
      exact ⟨z,h₁,h₂,fun h => (h' h).elim⟩
  choose c hn hc hd using h
  have ht : Tendsto c atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => (hc i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat), .of_forall hn⟩
  exact (hs c ht).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hf.mono fun i hi => (hd i hi).le) tendsto_one_div_add_atTop_nhds_zero_nat)

end Pendulum.Spherical
