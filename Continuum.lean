module

public import Pendulum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# From the local heat estimate to the two-arc limit

Here n indexes the sequence of walks. N n counts all steps, and m n counts
the steps on the first arc. The limit in Theorem S38.4 concerns the midpoint
source with even N and arbitrary parity of m. The estimates on a single
pair and on the high angular momenta are analytic inputs from §S38.11.
-/

@[expose] public section
noncomputable section
namespace Pendulum
open Filter Topology


/-- If the first arc occupies a fraction tending to x, the complementary arc
occupies a fraction tending to 1 − x. -/
theorem complement_fraction {N m : ℕ → ℕ} {x : ℝ}
    (hN : Tendsto N atTop atTop) (hle : ∀ᶠ n in atTop, m n ≤ N n)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x)) :
    Tendsto (fun n => ((N n - m n : ℕ) : ℝ) / N n) atTop (𝓝 (1-x)) := by
  refine (tendsto_const_nhds.sub hm).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hle] with n hn hmn
  have hpos : (0 : ℝ) < N n := by exact_mod_cast hn
  rw [Nat.cast_sub hmn, sub_div, div_self hpos.ne']

/-- In the scaling of (S38.13) the complete pairs in an arc of m steps
have limiting heat time ξ²x. An unpaired step changes the fraction by at
most 1/N, so no parity assumption on the arc is needed. -/
theorem arc_scaling {N m : ℕ → ℕ} {δ : ℕ → ℝ} {x ξ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun n => m n / 2) atTop atTop ∧
    Tendsto (fun n => 2 * (((m n / 2 : ℕ) : ℝ) * (δ n)^2)) atTop (𝓝 (ξ^2*x)) := by
  have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hpos := hN'.eventually (eventually_gt_atTop 0)
  refine ⟨?_, ?_, ?_⟩
  · refine (hs.div_atTop (Real.tendsto_sqrt_atTop.comp hN')).congr' ?_
    filter_upwards [hs.eventually (lt_mem_nhds hξ)] with n hn
    exact mul_div_cancel_left₀ _ (left_ne_zero_of_mul hn.ne')
  · have hlarge : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
      refine (hm.pos_mul_atTop hx hN').congr' ?_
      filter_upwards [hpos] with n hn
      exact div_mul_cancel₀ _ hn.ne'
    exact (Nat.tendsto_div_const_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_iff.mp hlarge)
  · have hrem : Tendsto (fun n => ((m n % 2 : ℕ) : ℝ) / N n) atTop (𝓝 0) := by
      refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1) ?_ ?_ hN'
      · exact Eventually.of_forall fun n => Nat.cast_nonneg _
      · apply Eventually.of_forall
        intro n
        exact_mod_cast (show m n % 2 ≤ 1 by omega)
    have hfrac := hm.sub hrem
    rw [sub_zero] at hfrac
    refine ((hs.pow 2).mul hfrac).congr' ?_
    filter_upwards [hpos] with n hn
    have hdiv : (m n : ℝ) = ((m n % 2 : ℕ) : ℝ) + 2 * ((m n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (m n) 2).symm
    rw [mul_pow, Real.sq_sqrt hn.le, ← sub_div, hdiv, add_sub_cancel_left]
    field_simp

/-- Field on an arc of m steps. Use the opposite source sign for the second arc. -/
def field (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n * (N n : ℝ) / (2 * Real.cos (δ n / 2) * (m n : ℝ))

/-- As the arc fraction tends to x > 0 and the step shrinks, its field tends to h₀/(2x). -/
theorem field_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hd : Tendsto δ atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (field N m δ h) atTop (𝓝 (h₀ / (2*x))) := by
  have hcos : Tendsto (fun n => Real.cos (δ n / 2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, zero_div, Real.cos_zero] using
      (Real.continuous_cos.tendsto (0 / 2)).comp (hd.div_const 2)
  have hden : Tendsto (fun n => 2 * Real.cos (δ n / 2) * ((m n : ℝ) / N n))
      atTop (𝓝 (2*x)) := by
    simpa only [mul_one] using (hcos.const_mul 2).mul hm
  refine (hh.div hden (mul_pos zero_lt_two hx).ne').congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [field, Pi.div_apply, ← mul_div_mul_right (h n) _ hn', mul_assoc, div_mul_cancel₀ _ hn']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Op" => E →L[ℂ] E

/-- Inputs to the short proof of (S38.15) in §S38.11. For each test vector,
the same reference orbit is sampled for every n. Only continuity at the
final time is required. The last field bounds the defect of a single pair. -/
structure Estimates (H : Calculus E) (K : ℝ → ℝ → Op)
    (P R : ℕ → Op) (r : ℕ → ℕ) (δ b : ℕ → ℝ) (t b₀ : ℝ) where
  c : ℝ
  g : ℝ
  M : ℝ
  hc : 0 ≤ c
  hg : 0 < g
  hM : 0 ≤ M
  pair : ∀ᶠ n in atTop, ‖P n‖ ≤ 1 ∧ ‖R n‖ ≤ 1 ∧ ‖P n - R n‖ ≤ c * (δ n)^2
  free : ∀ L : ℕ, 2 ≤ L → ∀ᶠ n in atTop, ∃ u : ℝ, 0 ≤ u ∧
    u ≤ 1 - g * (L:ℝ)^2 * (δ n)^2 ∧ ∀ k : ℕ, ‖R n ^ k * H.Q L‖ ≤ u^k
  smoothing : ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
    H.S (P n ^ j) ∧ H.size (P n ^ j) ≤ M
  heat : H.S (K b₀ t)
  initial : ∀ i, K b₀ 0 (H.e i) = H.e i
  continuous : ∀ i, ContinuousAt (fun s => K b₀ s (H.e i)) t
  localError : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : ℕ, j < r n →
    ‖P n (K b₀ (2 * ((j:ℝ) * (δ n)^2)) (H.e i)) -
      K b₀ (2 * (((j+1 : ℕ) : ℝ) * (δ n)^2)) (H.e i)‖ ≤
        C * (δ n)^2 * ((δ n)^2 + |b n - b₀|)

variable {H : Calculus E} {K : ℝ → ℝ → (E →L[ℂ] E)}
  {P R : ℕ → (E →L[ℂ] E)} {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ}

/-- A positive limiting heat time forces the number of pairs to diverge. -/
theorem pairs_grow (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro L
  have hsmall : Tendsto (fun n => 2 * ((L:ℝ) * (δ n)^2)) atTop (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul (L:ℝ)).const_mul 2
  filter_upwards [hsmall.eventually_lt clock ht] with n hn
  by_contra! h
  have hle : (r n : ℝ) ≤ L := by exact_mod_cast h.le
  exact hn.not_ge (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by norm_num))

/-- Sample the fixed heat orbit at times 2jδ². Both the accumulated
defect and the final-time limit follow from the scalar parameter limits. -/
def Estimates.comparison (D : Estimates H K P R r δ b t b₀)
    (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) (i : ℕ) :
    Consistent P r (H.e i) (K b₀ t (H.e i)) where
  v n j := K b₀ (2 * ((j:ℝ) * (δ n)^2)) (H.e i)
  d n := (D.localError i).choose * (δ n)^2 * ((δ n)^2 + |b n - b₀|)
  initial n := by simpa using D.initial i
  localError := (D.localError i).choose_spec.2
  small := by
    have he : Tendsto (fun n => (δ n)^2 + |b n - b₀|) atTop (𝓝 0) := by
      simpa using (hd.pow 2).add (hb.sub_const b₀).abs
    have h := (clock.mul_const ((D.localError i).choose / 2)).mul he
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  endTime := (D.continuous i).tendsto.comp clock

/-- Assemble the inputs used by the archived operator proof. We take
a = t/4 and B = t, since twice the pair count times δ² tends to t > 0. -/
def Estimates.arc (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) : Arc H where
  P := P
  R := R
  r := r
  τ n := (δ n)^2
  K := K b₀ t
  a := t/4
  b := t
  c := D.c
  g := D.g
  M := D.M
  ha := by positivity
  hc := D.hc
  hg := D.hg
  hM := D.hM
  large := pairs_grow ht hd clock
  scale := by
    filter_upwards [clock.eventually (lt_mem_nhds (show t/2 < t by linarith)),
      clock.eventually (gt_mem_nhds (show t < 2*t by linarith))] with n h₁ h₂
    exact ⟨sq_nonneg _, by linarith, by linarith⟩
  pair := D.pair
  free := D.free
  smoothing := D.smoothing
  heat := D.heat
  test := D.comparison hd hb clock

/-- The number of complete two-step blocks on the indicated arc. -/
def pairs (m : ℕ → ℕ) (n : ℕ) := m n / 2

/-- Two free steps in the slow directions. -/
def freePair (T : ℕ → Op) (n : ℕ) := (T n)^2

/-- The gauged pair in (S38.10), written as the product of two steps.
In the application U is the half-phase multiplier and V its inverse. -/
def gaugedPair (T U V : ℕ → Op) (n : ℕ) := (U n * T n * V n) * (V n * T n * U n)

/-- The finite midpoint trace in (S38.11)–(S38.12). The second gauge is
oriented for its spare step, so its factors reverse roles in the second pair. -/
def midpointTrace (H : Calculus E) (N m : ℕ → ℕ) (T : ℕ → Op)
    (L R : Gauge E) (n : ℕ) : ℂ :=
  H.form (gaugedPair T L.U L.V n ^ pairs m n)
    (atJoin (fun i => decide (m i % 2 = 0)) (spare T L) (spare T R) n *
      gaugedPair T R.V R.U n ^ pairs (N - m) n)

/-- Split the free trace after the complete pairs of the first arc. -/
def freeTrace (H : Calculus E) (N m : ℕ → ℕ) (T : ℕ → Op) (n : ℕ) : ℂ :=
  H.form (T n ^ (2 * pairs m n)) (T n ^ (N n - 2 * pairs m n))

/-- The two limiting heat operators in (S38.14), paired in arc order.
The zero-field value gives the limiting normalization. -/
def heatTrace (H : Calculus E) (K : ℝ → ℝ → Op) (x ξ h₀ : ℝ) : ℂ :=
  H.form (K (h₀ / (2*x)) (ξ^2*x)) (K (-h₀ / (2*(1-x))) (ξ^2*(1-x)))

/-- After removing the complete pairs of the first free arc, the remaining
steps are the join followed by the complete pairs of the second arc.
For an even total length the join contributes either zero or two steps. -/
theorem free_split (T : ℕ → Op) (N m : ℕ → ℕ) (n : ℕ)
    (he : Even (N n)) (hle : m n ≤ N n) :
    (T n) ^ (N n - 2 * (m n / 2)) =
      atJoin (fun i => decide (m i % 2 = 0)) T T n * ((T n)^2)^((N n - m n) / 2) := by
  obtain ⟨k, hk⟩ := he
  simp only [atJoin, decide_eq_true_eq, ← pow_mul]
  split
  · rw [one_mul]
    congr 1
    omega
  · rw [← sq, ← pow_add]
    congr 1
    omega

variable [Nontrivial E]

/-- For each fixed cutoff, the high-degree tail is eventually bounded
by the explicit constant of §S38.11 divided by L. -/
theorem arc_tail (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ n in atTop, H.size (P n ^ r n * H.Q L) ≤
      D.M * (D.c * t + 2 / (D.g * (t/4))) / L := by
  simpa only [word, one_mul, Estimates.arc] using long_tail (D.arc ht hd hb clock) identity_mark L hL

/-- Conditional form of Theorem S38.5. The input error concerns a single
pair applied to the reference orbit. The conclusion controls the long product. -/
theorem block_limit (D : Estimates H K P R r δ b t b₀)
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => H.size (P n ^ r n - K b₀ t)) atTop (𝓝 0) :=
  block (D.arc ht hd hb clock)

/-- The sequential two-arc limit for an even walk, with either parity of
the separation. The four sets of estimates concern the two gauged arcs and
their zero-field counterparts. The conclusions include both trace limits,
eventual nonvanishing of the denominator and the normalized limit. -/
theorem continuum_limit {N m : ℕ → ℕ} {h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀))
    {T : ℕ → Op} (ht : Mark T) (L R : Gauge E)
    (D₁ : Estimates H K (gaugedPair T L.U L.V) (freePair T) (pairs m)
      δ (field N m δ h) (ξ^2*x) (h₀ / (2*x)))
    (D₂ : Estimates H K (gaugedPair T R.V R.U) (freePair T) (pairs (N-m))
      δ (field N (N-m) δ (-h)) (ξ^2*(1-x)) (-h₀ / (2*(1-x))))
    (F₁ : Estimates H K (freePair T) (freePair T) (pairs m) δ 0 (ξ^2*x) 0)
    (F₂ : Estimates H K (freePair T) (freePair T) (pairs (N-m)) δ 0 (ξ^2*(1-x)) 0)
    (h0 : heatTrace H K x ξ 0 ≠ 0) :
    Tendsto (midpointTrace H N m T L R) atTop (𝓝 (heatTrace H K x ξ h₀)) ∧
    Tendsto (freeTrace H N m T) atTop (𝓝 (heatTrace H K x ξ 0)) ∧
    (∀ᶠ n in atTop, freeTrace H N m T n ≠ 0) ∧
    Tendsto (fun n => midpointTrace H N m T L R n / freeTrace H N m T n)
      atTop (𝓝 (heatTrace H K x ξ h₀ / heatTrace H K x ξ 0)) := by
  have hy' : 0 < 1 - x := sub_pos.mpr hy
  have hm' : Tendsto (fun n => ((N-m) n : ℝ) / N n) atTop (𝓝 (1-x)) :=
    complement_fraction hN hle hm
  obtain ⟨hd, _, c₁⟩ := arc_scaling hN hx hξ hm hs
  have c₂ := (arc_scaling hN hy' hξ hm' hs).2.2
  have hb₁ := field_limit hN hx hm hd hh
  have hb₂ : Tendsto (field N (N-m) δ (-h)) atTop (𝓝 (-h₀ / (2*(1-x)))) :=
    field_limit hN hy' hm' hd hh.neg
  have t₁ : 0 < ξ^2*x := by positivity
  have t₂ : 0 < ξ^2*(1-x) := by positivity
  let A := D₁.arc t₁ hd hb₁ c₁
  let B := D₂.arc t₂ hd hb₂ c₂
  let F := F₁.arc t₁ hd tendsto_const_nhds c₁
  let G := F₂.arc t₂ hd tendsto_const_nhds c₂
  let even := fun i => decide (m i % 2 = 0)
  have hz : Tendsto (midpointTrace H N m T L R) atTop (𝓝 (heatTrace H K x ξ h₀)) :=
    two_arcs A B (join_limit ht L R even)
  have hw : Tendsto (freeTrace H N m T) atTop (𝓝 (heatTrace H K x ξ 0)) := by
    simp only [heatTrace, neg_zero, zero_div]
    refine (two_arcs F G (either_parity even ht ht)).congr' ?_
    filter_upwards [he, hle] with n hn hmn
    change H.form (((T n)^2)^(m n / 2))
      (atJoin even T T n * ((T n)^2)^((N n-m n)/2)) = _
    rw [freeTrace, pairs, ← pow_mul, free_split T N m n hn hmn]
  exact ⟨hz, hw, hw.eventually (eventually_ne_nhds h0), hz.div hw h0⟩

end Pendulum
end
