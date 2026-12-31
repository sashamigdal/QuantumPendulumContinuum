module

public import Spherical.DifferenceOutgoing
public import Spherical.MeanLimit

/-!
# Continuum limit for a single outgoing edge

The first coordinate difference consumes one pair of steps. Its
scaled transfer converges weakly after smoothing by the remaining
arc, and the second arc converges in Hilbert–Schmidt norm. This
gives the trace limit for each parity of the second mark.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory ContinuousLinearMap

theorem GaugedDerivative.exists (e : Point) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ K : Op, HS K ∧ GaugedDerivative e b t K := by
  let δ (n : ℕ) := Real.sqrt ((t/2)/n)
  have hd : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (t/2)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_zero] using h.sqrt
  have hp : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold δ
    positivity
  have hr : Tendsto (fun n : ℕ => 2*((n:ℝ)*(δ n)^2)) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold δ; rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨K,hK,hg,_⟩ := markedPair_limit (r := id) ht hd hp (tendsto_const_nhds (x := b)) hr e
  exact ⟨K,hK,hg⟩

/-- The unique smoothed, phase-conjugated commutator with Δ/4 for t > 0. -/
def gaugedRotor (e : Point) (b t : ℝ) : Op :=
  if ht : 0 < t then (GaugedDerivative.exists e b ht).choose else 0

theorem gaugedRotor_spec (e : Point) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HS (gaugedRotor e b t) ∧ GaugedDerivative e b t (gaugedRotor e b t) := by
  rw [gaugedRotor,dite_eq_left ht]
  exact (GaugedDerivative.exists e b ht).choose_spec

private theorem forward_one {δ a : ℕ → ℝ} {a₀ : ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) :
    Insertion (fun n => vertexForward (δ n) (a n)) 1 := by
  have ht : Insertion (fun n => step (δ n)) 1 :=
    ⟨(step_mark _ hd).bound, (step_mark _ hd).strong⟩
  have he := ((Insertion.of_phase ha).mul ht).mul (Insertion.of_phase ha.neg)
  simp only [mul_one, phase_cancel] at he
  refine he.congr ?_
  filter_upwards [hp,hd.eventually_le_const (show 0 < Real.pi/4 by positivity)] with n hn hs
  rw [vertexForward,fullStep_eq_step _ ⟨hn,hs⟩]

theorem outgoingJoin_limit {m : ℕ → ℕ} {δ a b : ℕ → ℝ} {a₀ b₀ : ℝ} {even : Bool}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (he : ∀ᶠ n in atTop, evenMark (m n) = even) (f : Point) :
    Strong (fun n => outgoingJoin (m n) (δ n) (a n) (b n) f)
      (phase (secondPhaseArg even (a₀-b₀)) * coordOp f) := by
  have hF : Insertion (fun _ => coordOp f) (coordOp f) :=
    ⟨.of_forall fun _ => coordOp_norm f, fun _ => tendsto_const_nhds⟩
  suffices h : Insertion (fun n => outgoingJoin (m n) (δ n) (a n) (b n) f)
      (phase (secondPhaseArg even (a₀-b₀)) * coordOp f) from ⟨⟨1,h.bound⟩,h.strong⟩
  cases even with
  | true =>
    rw [secondPhaseArg,ite_eq_left rfl,neg_sub]
    refine ((Insertion.of_phase (hb.sub ha)).mul hF).congr ?_
    filter_upwards [he] with n hn
    rw [outgoingJoin,ite_eq_left (of_decide_eq_true hn)]
  | false =>
    have h := (((forward_one hd hp ha).mul (Insertion.of_phase (ha.sub hb))).mul hF).mul
      (forward_one hd hp hb.neg)
    rw [one_mul,mul_one] at h
    refine h.congr ?_
    filter_upwards [he] with n hn
    rw [outgoingJoin,ite_eq_right (of_decide_eq_false hn)]

/-- Scaled outgoing increment in the two-field heat trace. -/
def outgoingHeatTrace (even : Bool) (x ξ a b : ℝ) (e f : Point) : ℂ :=
  (ξ:ℂ)^2 * diagonalTrace (phase (a-b) * gaugedRotor e a (ξ^2*x) *
    (phase (secondPhaseArg even (a-b)) * coordOp f * rotor b (ξ^2*(1-x))))


def outgoingValue {N : ℕ} (m : ℕ) (e f : Point) (X : Polygon N) : ℂ :=
  (slowCoord N e X 1 - slowCoord N e X 0) * slowCoord N f X m

@[fun_prop] theorem outgoingValue_continuous (N m : ℕ) (e f : Point) :
    Continuous (fun X : Polygon N => outgoingValue m e f X) := by
  unfold outgoingValue slowCoord
  fun_prop

def outgoingIntegral {N : ℕ} (m : ℕ) (β a b : ℝ) (e f : Point)
    (hb : 0 < β ∧ β < Real.pi) (h6 : 6 ≤ N) :=
  ∫ X, outgoingValue m e f X * vertexPhase N m a b north X ∂closedPathMeasure β hb N h6

/-- The two field strengths may converge independently. -/
theorem outgoing_limit
    {N m : ℕ → ℕ} {β a b : ℕ → ℝ} {x ξ a₀ b₀ : ℝ} {even : Bool}
    (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (h6 : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (ha : Tendsto a atTop (𝓝 a₀)) (hc : Tendsto b atTop (𝓝 b₀)) (e f : Point) :
    Tendsto (fun n => (N n:ℂ) * outgoingIntegral (m n) (β n) (a n) (b n) e f (hb n) (h6 n))
      atTop (𝓝 (outgoingHeatTrace even x ξ a₀ b₀ e f)) := by
  have hi := marks_interior hN hx hy hm
  have hy' : 0 < 1-x := sub_pos.mpr hy
  have hm' := complement_fraction hN (hi.mono fun _ h => h.2.le) hm
  obtain ⟨hd,hk,ht⟩ := arc_scaling hN hx hξ hm hs
  have hu := (arc_scaling hN hy' hξ hm' hs).2.2
  have hp : ∀ᶠ n in atTop, 0 < Real.pi - β n := .of_forall fun n => sub_pos.mpr (hb n).2
  have ht' : Tendsto (fun n => 2 * (((m n/2-1:ℕ):ℝ)*(Real.pi-β n)^2)) atTop (𝓝 (ξ^2*x)) := by
    have h := ht.sub ((hd.pow 2).const_mul 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    rw [Nat.cast_sub hn,Nat.cast_one]
    ring
  have hX : Strong (fun n => adjoint (phase (a n-b n))) (adjoint (phase (a₀-b₀))) := by
    simp only [phase_adjoint]
    exact Strong.of_norm (phase_continuous.continuousAt.tendsto.comp (ha.sub hc).neg)
  have hY := outgoingJoin_limit hd hp ha hc hpar f
  obtain ⟨K,_,hg,h⟩ := markedPair_trace_limit (by positivity) hd hp ha ht'
    (by positivity) hc hu e hX hY
  rw [hg.unique (gaugedRotor_spec _ _ (by positivity)).2] at h
  have hL := (hs.pow 2).ofReal.mul h
  rw [Complex.ofReal_pow] at hL
  refine hL.congr' ?_
  · filter_upwards [hi,hp,hk.eventually (eventually_ge_atTop 1),
      hd.eventually_le_const (show 0 < Real.pi/4 by positivity)] with n hn hpos hk' hsmall
    have hp' : 0 < Real.pi-(Real.pi-β n) ∧ Real.pi-(Real.pi-β n) < Real.pi := by
      simpa only [sub_sub_cancel] using hb n
    have hfin := outgoing_integral_trace _ (a n) (b n) e f ⟨hpos,hsmall⟩ (he n) (h6 n)
      (by omega) hn.2 hp'
    simp only [sub_sub_cancel] at hfin
    unfold outgoingIntegral outgoingValue
    rw [hfin,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rw [mul_assoc]
    rfl

end Pendulum.Spherical
