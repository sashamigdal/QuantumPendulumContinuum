module

public import Spherical.FixedAngles
public import Spherical.TraceBounds

/-!
# Gaussian damping near the zero turning angle

At small physical angles the phase between successive steps has the
same sign at each interior site. Its separation from the constants
still forces a gap of order β² every two steps. The smooth stretches
of the walk have total cost O(1 + 1/(N β²)), absorbed by the return
mass for an even loop. This gives an endpoint estimate for densities
sufficiently suppressed near zero.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

/-- A small-angle stretch with a contraction after each step gives
the same smoothing estimate as the alternating phase. -/
theorem small_angle_smoothing {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    {U : Op} (hU : ‖U‖ ≤ 1) {j : ℕ} (hj : 4 ≤ j) :
    HS ((U * fullStep β)^j) ∧
    hsNorm ((U * fullStep β)^j) ≤ Real.sqrt (2 + 56 / (j * (gap * β^2))) := by
  let D := profile β
  obtain ⟨V,hV,h⟩ := profile_factor _ β hd hu (step_apply β hd hu)
  rw [fullStep_eq_step _ ⟨hd,hu⟩]
  have ht (n : ℕ) : D.Tests n ((U * step β)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact D.tests_zero norm_one.le
    | succ n ih =>
      rw [pow_succ]
      have h' := D.tests_right (D.tests_clip (D.tests_right ih hU)) hV
      simpa only [h, D, ← mul_assoc] using h'
  have hg := gap_pos
  have hp : 0 < j := by omega
  exact D.tests_hs (ht j) fun n =>
    (profile_partial_sharp β hd hj n).trans (simplify_sqrt_bound (by positivity))

private theorem small_pair_gap {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {β b : ℝ}, 0 < β → β ≤ Real.pi/4 → a ≤ |b| →
      ‖(phase (2*b) * fullStep β)^2‖ ≤ Real.exp (-(c*β^2)) := by
  obtain ⟨d,hd,hd',hsep⟩ := phase_separation ha
  have := gap_pos
  refine ⟨d^2/16 * gap, by positivity, fun {β b} hβ hu hb => ?_⟩
  rw [fullStep_eq_step _ ⟨hβ,hu⟩, sq, mul_assoc, ← mul_assoc (step β)]
  refine (norm_mul_le _ _).trans ?_
  rw [phase_norm, one_mul, mul_assoc (d^2/16), ← neg_mul]
  have hfix : step β (basis 0) = basis 0 := by simp [step_basis β hβ hu]
  exact sandwich_gap (by positivity) hd hd' (step_norm β) hfix (phase_norm _).le (hsep hb)
    (step_energy hβ hu)

theorem small_arc_decay_from_gap {β b c : ℝ} {N m : ℕ} {X Y : Op}
    (hd : 0 < β) (hu : β ≤ Real.pi/4) (hc : 0 < c)
    (hg : ‖(phase (2*b) * fullStep β)^2‖ ≤ Real.exp (-(c*β^2)))
    (hN : 48 ≤ N) (hm : N ≤ 2*(m+1)) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖diagonalTrace (X * (phase (2*b) * fullStep β)^m * Y)‖ ≤
        traceScale (N*β^2) * Real.exp (-(c/8)*(N*β^2)) := by
  let j := N/12
  let k := m-(j+j)
  have hj : 4 ≤ j := by unfold j; omega
  have hj' : (N:ℝ) ≤ 16 * j := by exact_mod_cast (show N ≤ 16*j by unfold j; omega)
  have hk : N ≤ 8*(k/2) := by unfold k j; omega
  obtain ⟨hs,hb'⟩ := small_angle_smoothing hd hu (phase_norm (2*b)).le hj
  have hp := long_power (product_unit (phase_norm _).le (fullStep_norm _))
    (mul_pos hc (sq_pos_of_pos hd)) hg hk
  have hgap := gap_pos
  have hn : 0 < N := by omega
  have hB : 2 + 56 / (j * (gap * β^2)) ≤ traceScale (N*β^2) := by
    have : 0 < j := by omega
    unfold traceScale
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ gap * β^2)]
  rw [show m = j+j+k by unfold k j; omega]
  refine long_trace hx hy hs (hb'.trans (Real.sqrt_le_sqrt hB))
    (by unfold traceScale; positivity) (hp.trans_eq ?_)
  congr 1
  ring

theorem small_arc_decay {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {β b : ℝ} {N m : ℕ} {X Y : Op}, 0 < β → β ≤ Real.pi/4 →
      a ≤ |b| → 48 ≤ N → N ≤ 2*(m+1) → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * (phase (2*b) * fullStep β)^m * Y)‖ ≤
        traceScale (N*β^2) * Real.exp (-c*(N*β^2)) := by
  obtain ⟨c,hc,hg⟩ := small_pair_gap ha
  refine ⟨c/8, by positivity, ?_⟩
  intro β b N m X Y hd hu hb hN hm hx hy
  exact small_arc_decay_from_gap hd hu hc (hg hd hu hb) hN hm hx hy

/-- Reflection leaves the even free trace unchanged. -/
theorem fullStep_trace_reflected {β : ℝ} (hb : 0 < β ∧ β < Real.pi) {N : ℕ}
    (hs : 6 ≤ N) (he : Even N) :
    diagonalTrace (fullStep (Real.pi-β) ^ N) = diagonalTrace (fullStep β ^ N) := by
  have h : 0 < Real.pi-β ∧ Real.pi-β < Real.pi := by constructor <;> linarith [hb.1,hb.2]
  rw [fullStep_trace _ h _ hs,fullStep_trace _ hb _ hs]
  congr 1
  refine tsum_congr fun l => ?_
  rw [p_reflect, mul_pow, ← pow_mul, mul_comm l N, pow_mul, he.neg_one_pow, one_pow, one_mul]

theorem small_ratio_from_arcs {β h a c : ℝ} {N m : ℕ} (hN : 48 ≤ N) (he : Even N)
    (hm : 0 < m) (hn : m < N) (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (h1 : a ≤ |coupling N m β h|) (h2 : a ≤ |coupling N (N-m) β (-h)|)
    (hg : ∀ {b : ℝ} {j : ℕ} {X Y : Op}, a ≤ |b| → N ≤ 2*(j+1) → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * (phase (2*b) * fullStep β)^j * Y)‖ ≤
        traceScale (N*β^2) * Real.exp (-c*(N*β^2))) :
    ‖midpointWalk N m β h / midpointWalk N m β 0‖ +
      ‖vertexWalk N m β h / vertexWalk N m β 0‖ ≤
        (16 + 7168/gap) * Real.exp (-c*(N*β^2)) := by
  have hb : 0 < β ∧ β < Real.pi := ⟨hd,by linarith⟩
  have hs : 6 ≤ N := by omega
  have hpos := norm_pos_iff.mpr (midpointWalk_zero_ne N m _ hb hs he hm hn)
  have hwalk := walk_arc_envelope_of_couplings hb h1 h2 hs hm hn hg
  rw [norm_div, norm_div, vertexWalk_zero _ _ _ hm hn, ← midpointWalk_zero _ _ _ hm hn,
    ← add_div, div_le_iff₀ hpos, mul_right_comm]
  have hp := gap_pos
  have ht : 0 < N * β^2 := by
    have : 0 < N := by omega
    positivity
  rw [← mul_assoc] at hwalk
  refine hwalk.trans (mul_le_mul_of_nonneg_right
    ((traceScale_le ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (Real.exp_pos _).le)
  rw [midpointWalk_zero _ _ _ hm hn, closedWalk_free_trace _ hb _ hs,
    ← fullStep_trace_reflected hb hs he]
  exact (fullStep_trace_lower hb hs he).trans (Complex.re_le_norm _)

/-- Both normalized walks are exponentially damped in N β² at the
zero-angle endpoint, uniformly in the two marks. -/
theorem small_angle_ratio {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N m : ℕ} {β h : ℝ}, 48 ≤ N → Even N → 0 < m → m < N →
      0 < β → β ≤ Real.pi/4 → a ≤ |h| →
      ‖midpointWalk N m β h / midpointWalk N m β 0‖ +
      ‖vertexWalk N m β h / vertexWalk N m β 0‖ ≤
        (16 + 7168/gap) * Real.exp (-c*(N*β^2)) := by
  obtain ⟨c,hc,hg⟩ := small_arc_decay (half_pos ha)
  refine ⟨c,hc,?_⟩
  intro N m β h hN he hm hn hd hu hh
  have hp : 0 < β ∧ β < Real.pi := ⟨hd,by linarith⟩
  exact small_ratio_from_arcs hN he hm hn hd hu (coupling_lower hm hn.le ha hh hp)
    (coupling_lower (by omega) (Nat.sub_le _ _) ha (by rwa [abs_neg]) hp)
    (fun h' hj hx hy => hg hd hu h' hN hj hx hy)

end Pendulum.Spherical
