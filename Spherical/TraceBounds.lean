module

public import Spherical.FeynmanKac
public import Spherical.MarkAverage
public import Spherical.TraceEnvelope
public import Spherical.ScaledAngles
public import Spherical.ReturnLower

/-!
# Return mass and bounds for the midpoint trace

The free trace controls the modulus at every length. Passing through
a sequence of actual even walks gives the upper Feynman–Kac bound.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem fullStep_trace_upper {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) {N : ℕ}
    (hn : 8 ≤ N) (he : Even N) :
    (diagonalTrace (fullStep (Real.pi-δ) ^ N)).re ≤ 1 + 42 / (gap * (N * δ^2)) := by
  have hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith
  obtain ⟨k,hk⟩ := he
  have hk' : 4 ≤ k := by omega
  rw [fullStep_trace _ hb _ (by omega), Complex.ofReal_re, hk, ← two_mul k]
  have h (l : ℕ) : p l (Real.pi-δ) ^ (2*k) = (p l δ ^ k)^2 := by
    rw [p_reflect, mul_pow, ← pow_mul, mul_comm l, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow,
      pow_mul, pow_right_comm, one_mul]
  simp_rw [h]
  refine (p_sum_le k δ hd hu hk').trans ?_
  have : 0 < k := by omega
  have := gap_pos
  push_cast
  field_simp
  linarith

theorem heatTrace_bound {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    ‖heatTrace calculus rotor x ξ h‖ ≤ (heatTrace calculus rotor x ξ 0).re := by
  let N := fun n : ℕ => 2 * n
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by unfold N; omega) tendsto_id
  have he : ∀ᶠ n in atTop, Even (N n) := .of_forall fun _ => even_two_mul _
  have hm := mark_floor_limit hN hx
  obtain ⟨hA,hB,_⟩ := geometric_limit hN he hx hy hξ hm (scaled_mesh hN ξ)
    (tendsto_const_nhds (x := h))
  refine le_of_tendsto_of_tendsto hA.norm (Complex.continuous_re.continuousAt.tendsto.comp hB) ?_
  have hs := scaledAngle_mem hN (pow_pos hξ 2)
  simp only [scaledAngle, Real.sqrt_sq hξ.le] at hs
  filter_upwards [hN.eventually (eventually_ge_atTop 6), marks_interior hN hx hy hm, hs]
    with n hn hi hb
  simp only [Function.comp_apply, midpointWalk_zero _ _ _ hi.1 hi.2]
  exact midpointWalk_bound _ _ _ _ hb hn hi.1 hi.2

/-- Two-sided Feynman–Kac inequality at every interior mark and every
real source. The trace is real and the lower bound is strictly positive. -/
theorem feynman_kac {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    (heatTrace calculus rotor x ξ h).im = 0 ∧
    (heatTrace calculus rotor x ξ 0).re * Real.exp (-h^2 * ξ^2/(64*x*(1-x))) ≤
      (heatTrace calculus rotor x ξ h).re ∧
    (heatTrace calculus rotor x ξ h).re ≤ (heatTrace calculus rotor x ξ 0).re :=
  ⟨(feynman_kac_lower hx hy hξ h).1, (feynman_kac_lower hx hy hξ h).2,
    (Complex.re_le_norm _).trans (heatTrace_bound hx hy hξ h)⟩

/-- Cancelling the common return scale in the finite and continuum
bounds leaves a constant in front of the Gaussian. -/
theorem traceScale_le {u : ℝ} (hu : 0 < u) :
    2 * traceScale u ≤ (16 + 7168/gap) * ((1 + 1/u)/4) := by
  have := gap_pos
  unfold traceScale
  field_simp
  nlinarith

/-- The normalized two observables have uniform Gaussian decay through
the entire range of separation fractions, including the two end cells. -/
theorem ratio_envelope {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N m : ℕ} {δ h : ℝ}, 32 ≤ N → Even N → 0 < m → m < N →
      0 < δ → δ ≤ Real.pi/4 → a ≤ |h| →
      ‖midpointWalk N m (Real.pi-δ) h / midpointWalk N m (Real.pi-δ) 0‖ +
      ‖vertexWalk N m (Real.pi-δ) h / vertexWalk N m (Real.pi-δ) 0‖ ≤
        (16 + 7168/gap) * Real.exp (-c*(N*δ^2)) := by
  obtain ⟨c,hc,hg⟩ := trace_envelope ha
  refine ⟨c,hc,?_⟩
  intro N m δ h hN he hm hn hd hu hh
  have hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith
  have hs : 6 ≤ N := by omega
  have hpos := norm_pos_iff.mpr (midpointWalk_zero_ne N m _ hb hs he hm hn)
  rw [norm_div, norm_div, vertexWalk_zero _ _ _ hm hn, ← midpointWalk_zero _ _ _ hm hn,
    ← add_div, div_le_iff₀ hpos, mul_right_comm]
  have hp := gap_pos
  have hu' : 0 < N * δ^2 := by
    have : 0 < N := by omega
    positivity
  refine (hg hN he hm hn hd hu hh).trans (mul_le_mul_of_nonneg_right
    ((traceScale_le hu').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (Real.exp_pos _).le)
  rw [midpointWalk_zero _ _ _ hm hn, closedWalk_free_trace _ hb _ hs]
  exact (fullStep_trace_lower ⟨hd, by linarith⟩ hs he).trans (Complex.re_le_norm _)

end Pendulum.Spherical
