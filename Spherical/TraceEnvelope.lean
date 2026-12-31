module

public import Spherical.BlockGap
public import Spherical.SharpSmoothing
public import Spherical.PathLimit

/-!
# An exponential envelope independent of the positions of the marks

From the longer arc reserve two stretches of ⌊N/16⌋ complete pairs for
Hilbert–Schmidt smoothing. At least N/16 pairs remain for exponential
decay. All other factors, including both endpoint phases, are contractions.
The estimate applies even to neighboring marks.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

theorem product_unit {A B : Op} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

theorem long_trace {A X Y : Op} {B E : ℝ} {j k : ℕ}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hs : HS (A^j))
    (hb : hsNorm (A^j) ≤ Real.sqrt B) (hp : 0 ≤ B) (hk : ‖A^k‖ ≤ E) :
    ‖diagonalTrace (X * A^(j+j+k) * Y)‖ ≤ B * E := by
  have hl : hsNorm (X * A^j) ≤ Real.sqrt B :=
    (hs.leftBound X).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hx).trans hb)
  have hr : hsNorm (A^j * (A^k * Y)) ≤ Real.sqrt B * E := by
    refine (hs.rightBound _).trans (mul_le_mul hb ?_ (norm_nonneg _) (Real.sqrt_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hk)
  rw [pow_add, pow_add, ← mul_assoc X, ← mul_assoc X, mul_assoc (X*A^j), mul_assoc (X*A^j),
    mul_assoc (A^j)]
  refine ((hs.left X).schwarz (hs.right (A^k*Y))).trans ?_
  refine (mul_le_mul hl hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc, Real.mul_self_sqrt hp]

/-- The constant multiplying the exponential in the one-trace estimate. -/
def traceScale (u : ℝ) : ℝ := 2 + 896 / (gap * u)

private theorem long_arc {N r : ℕ} {δ b c : ℝ} {X Y : Op} (hN : 32 ≤ N)
    (hr : N ≤ 4*r+2) (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hc : 0 < c)
    (hg : ∀ k : ℕ, ‖pair δ b ^ k‖ ≤ Real.exp (-(k:ℝ)*c*δ^2))
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖diagonalTrace (X * pair δ b ^ r * Y)‖ ≤
      traceScale (N*δ^2) * Real.exp (-(c/16)*(N*δ^2)) := by
  let j := N/16
  let k := r - (j+j)
  have hj : 2 ≤ j := by unfold j; omega
  have hj' : (N:ℝ) ≤ 32 * j := by exact_mod_cast (show N ≤ 32*j by unfold j; omega)
  have hk' : (N:ℝ) ≤ 16 * k := by exact_mod_cast (show N ≤ 16*k by unfold k j; omega)
  have he : r = j+j+k := by unfold k j; omega
  obtain ⟨hs,hb⟩ := pair_smoothing_sharp δ b hd hu hj
  have hp := gap_pos
  have hn : 0 < N := by omega
  have hB : 2 + 56 / (2 * (j:ℝ) * (gap * δ^2)) ≤ traceScale (N*δ^2) := by
    have : 0 < j := by omega
    unfold traceScale
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ gap * δ^2)]
  rw [he]
  refine long_trace hx hy hs (hb.trans (Real.sqrt_le_sqrt hB))
    (by unfold traceScale; positivity) ((hg k).trans (Real.exp_le_exp.mpr ?_))
  linarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ c*δ^2)]

private theorem forward_unit (δ a : ℝ) : ‖vertexForward δ a‖ ≤ 1 :=
  product_unit (product_unit (phase_norm _).le (fullStep_norm _)) (phase_norm _).le

private theorem join_unit (m : ℕ) (δ a b : ℝ) : ‖vertexJoin m δ a b‖ ≤ 1 := by
  unfold vertexJoin
  split
  · exact (phase_norm _).le
  · exact product_unit (product_unit (forward_unit _ _) (phase_norm _).le) (forward_unit _ _)

private theorem coupling_large {N m : ℕ} {a h δ : ℝ}
    (hm : 0 < m) (hn : m ≤ N) (ha : 0 < a) (hh : a ≤ |h|)
    (hd : 0 < δ) (hu : δ ≤ Real.pi/4) : a/2 ≤ |coupling N m (Real.pi-δ) h| := by
  have hc := Real.cos_pos_of_mem_Ioo (show δ/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith, by linarith⟩)
  rw [coupling_slow, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : 0 < 2 * Real.cos (δ/2) * (m:ℝ)),
    le_div_iff₀ (by positivity)]
  have hcos : Real.cos (δ/2) * (m:ℝ) ≤ N :=
    (mul_le_of_le_one_left (by positivity) (Real.cos_le_one _)).trans (by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_left hcos ha.le, mul_le_mul_of_nonneg_right hh
    (Nat.cast_nonneg (α := ℝ) N)]

private theorem two_arcs {N m : ℕ} {δ a b c : ℝ} (hN : 32 ≤ N) (hm : m < N)
    (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hc : 0 < c)
    (h₁ : ∀ k : ℕ, ‖pair δ a ^ k‖ ≤ Real.exp (-(k:ℝ)*c*δ^2))
    (h₂ : ∀ k : ℕ, ‖pair δ b ^ k‖ ≤ Real.exp (-(k:ℝ)*c*δ^2))
    {X Y : Op} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖diagonalTrace (pair δ a ^ (m/2) * (X * (pair δ b ^ ((N-m)/2) * Y)))‖ ≤
      traceScale (N*δ^2) * Real.exp (-(c/16)*(N*δ^2)) := by
  have hpow (u : ℝ) (j : ℕ) : ‖pair δ u ^ j‖ ≤ 1 :=
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (pair_norm δ u))
  by_cases h : N ≤ 2*m
  · have H := long_arc (r := m/2) hN (by omega) hd hu hc h₁ (X := 1) norm_one.le
      (product_unit hx (product_unit (hpow b ((N-m)/2)) hy))
    rwa [one_mul] at H
  · rw [← mul_assoc, ← mul_assoc]
    exact long_arc hN (by omega) hd hu hc h₂ (product_unit (hpow _ _) hx) hy

/-- Simultaneous bound for all marks. The scale variable u equals ξ². -/
theorem trace_envelope {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N m : ℕ} {δ h : ℝ}, 32 ≤ N → Even N → 0 < m → m < N →
      0 < δ → δ ≤ Real.pi/4 → a ≤ |h| →
      ‖midpointWalk N m (Real.pi-δ) h‖ + ‖vertexWalk N m (Real.pi-δ) h‖ ≤
        2 * traceScale (N*δ^2) * Real.exp (-c*(N*δ^2)) := by
  obtain ⟨c,hc,hg⟩ := pair_pow_gap (half_pos ha)
  refine ⟨c/16, by positivity, ?_⟩
  intro N m δ h hN he hm hn hd hu hh
  have hp : 0 < δ ∧ δ < Real.pi := ⟨hd, by linarith⟩
  let u := coupling N m (Real.pi-δ) h
  let v := coupling N (N-m) (Real.pi-δ) (-h)
  have h₁ := hg hd hu (coupling_large hm hn.le ha hh hd hu)
  have h₂ := hg hd hu (coupling_large (h := -h) (show 0 < N-m by omega) (Nat.sub_le _ _)
    ha (by rwa [abs_neg]) hd hu)
  rw [midpointWalk_paired N m _ h hp he (by omega) hm hn,
    vertexWalk_trace N m _ h hp he (by omega) hm hn, mul_assoc 2, two_mul]
  apply add_le_add
  · let X := if decide (m%2=0) then (1:Op) else vertexForward δ u * vertexForward δ (-v)
    have hx : ‖X‖ ≤ 1 := by
      unfold X
      split
      · exact norm_one.le
      · exact product_unit (forward_unit _ _) (forward_unit _ _)
    have hmid := two_arcs hN hn hd hu hc h₁ h₂ hx (Y := 1) norm_one.le
    simp only [pairedTrace, X, vertexForward, u, v, neg_neg, fullStep_eq_step _ ⟨hd,hu⟩,
      mul_one, pair] at hmid ⊢
    exact hmid
  · have hv := two_arcs hN hn hd hu hc h₁ h₂ (join_unit m δ u v) (phase_norm (u-v)).le
    simp only [vertexTrace, vertexPair, vertexForward, neg_neg, fullStep_eq_step _ ⟨hd,hu⟩]
    exact hv

end Pendulum.Spherical
