module

public import Spherical.PairCurvature
public import Spherical.SharpSmoothing
public import Spherical.Cyclic

/-!
# Uniform second differences of a finite free trace

Split the loop into two arcs. Each mixed term in the product rule has
a first difference on each arc, each retaining a smoothing half-arc.
In the two pure second differences the opposite arc supplies both
Hilbert–Schmidt factors. All estimates precede passage to the limit.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

private theorem form_central {P Q R A B C : Op} (hp : HS P) (hq : HS Q) (hr : HS R)
    (ha : HS A) (hb : HS B) (hc : HS C) :
    (form P A - form R C) - (form R C - form Q B) =
      form ((P-R)-(R-Q)) C + form R ((A-C)-(C-B)) +
      form (P-R) (A-C) + form (Q-R) (B-C) := by
  rw [(hp.closedSub hr).subL (hr.closedSub hq) hc, hp.subL hr hc, hr.subL hq hc,
    hr.subR (ha.closedSub hc) (hc.closedSub hb), hr.subR ha hc, hr.subR hc hb,
    hp.subL hr (ha.closedSub hc), hq.subL hr (hb.closedSub hc),
    hp.subR ha hc, hr.subR ha hc, hq.subR hb hc, hr.subR hb hc]
  abel

variable {N j k : ℕ} {a t δ u : ℝ}

private def smoothSize (a : ℝ) := Real.sqrt (2 + 448 / (gap*a))

private theorem smooth_pos (ha : 0 < a) : 0 < smoothSize a := by
  have := gap_pos
  unfold smoothSize
  positivity

private theorem smooth_half (ha : 0 < a) (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (hl : a ≤ N*δ^2) (hj : 2 ≤ j) (hk : N ≤ 16*j) (u : ℝ) :
    HS (pair δ u ^ j) ∧ hsNorm (pair δ u ^ j) ≤ smoothSize a := by
  obtain ⟨hs,hb⟩ := pair_smoothing_sharp δ u hd hu hj
  have hp : 0 < j := by omega
  have hg := gap_pos
  have hl' : a ≤ 16*j*δ^2 := hl.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk) (sq_nonneg _))
  refine ⟨hs,hb.trans (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hl' hg.le]

private theorem smooth_split (ha : 0 < a) (hN : 32 ≤ N) (hd : 0 < δ)
    (hu : δ ≤ Real.pi/4) (hl : a ≤ N*δ^2) (hk : N ≤ 6*k) (u : ℝ) :
    HS (pair δ u ^ (k/2)) ∧ hsNorm (pair δ u ^ (k/2)) ≤ smoothSize a ∧
    HS (pair δ u ^ (k-k/2)) ∧ hsNorm (pair δ u ^ (k-k/2)) ≤ smoothSize a := by
  have h := smooth_half (j := k/2) ha hd hu hl (by omega) (by omega) u
  exact ⟨h.1,h.2,smooth_half ha hd hu hl (by omega) (by omega) u⟩

private theorem smooth_form (ha : 0 < a) (hN : 32 ≤ N) (hd : 0 < δ)
    (hu : δ ≤ Real.pi/4) (hl : a ≤ N*δ^2) (hk : N ≤ 6*k) (X : Op) :
    ‖form X (pair δ 0 ^ k)‖ ≤ (smoothSize a)^2 * ‖X‖ ∧
    ‖form (pair δ 0 ^ k) X‖ ≤ (smoothSize a)^2 * ‖X‖ := by
  obtain ⟨hs,hb,hs',hb'⟩ := smooth_split ha hN hd hu hl hk 0
  have hpow : pair δ 0 ^ k = pair δ 0 ^ (k/2) * pair δ 0 ^ (k-k/2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hm := (smooth_pos ha).le
  rw [hpow]
  constructor
  · change ‖diagonalTrace (X * (_ * _))‖ ≤ _
    rw [← mul_assoc]
    refine ((hs.left X).schwarz hs').trans ((mul_le_mul ((hs.leftBound X).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) hb' (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_)
    ring
  · change ‖diagonalTrace ((_ * _) * X)‖ ≤ _
    rw [mul_assoc]
    refine (hs.schwarz (hs'.right X)).trans ((mul_le_mul hb ((hs'.rightBound X).trans
      (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))) (Real.sqrt_nonneg _) hm).trans_eq ?_)
    ring

private theorem smooth_increment (ha : 0 < a) (hN : 32 ≤ N) (hd : 0 < δ)
    (hu : δ ≤ Real.pi/4) (hl : a ≤ N*δ^2) (ht : N*δ^2 ≤ t)
    (hk : N ≤ 6*k) (hk' : k ≤ N) (hv : |u| ≤ 1) :
    hsNorm (pair δ u ^ k - pair δ 0 ^ k) ≤ 2*smoothSize a*(28*t*|u|) := by
  obtain ⟨hs,hb,_,_⟩ := smooth_split ha hN hd hu hl hk u
  obtain ⟨_,_,hs',hb'⟩ := smooth_split ha hN hd hu hl hk 0
  have he : pair δ u ^ k - pair δ 0 ^ k =
      pair δ u ^ (k/2) * (pair δ u ^ (k-k/2) - pair δ 0 ^ (k-k/2)) -
      (pair δ 0 ^ (k/2) - pair δ u ^ (k/2)) * pair δ 0 ^ (k-k/2) := by
    rw [mul_sub, sub_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le (by omega)]
    abel
  have hm := (smooth_pos ha).le
  rw [he]
  refine ((hs.right _).sub_estimate (hs'.left _)).2.trans ((add_le_add
    ((hs.rightBound _).trans (mul_le_mul hb
      (pair_pow_increment hd hu hv (by omega) ht) (norm_nonneg _) hm))
    ((hs'.leftBound _).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)))).trans ?_)
  rw [norm_sub_rev]
  have hh := pair_pow_increment (k := k/2) hd hu hv (by omega) ht
  linarith [mul_le_mul_of_nonneg_right hh hm]

private def curvatureBound (a t : ℝ) :=
  2*(smoothSize a)^2*(48*t + 2*(28*t)^2) + 2*(2*smoothSize a*(28*t))^2

private theorem pair_trace_explicit {a t : ℝ} (ha : 0 < a) :
    ∀ {N : ℕ} {δ u : ℝ}, 32 ≤ N → 0 < δ → δ ≤ Real.pi/4 →
      a ≤ N*δ^2 → N*δ^2 ≤ t → |u| ≤ 1 →
      ‖(diagonalTrace (pair δ u ^ (N/2)) - diagonalTrace (pair δ 0 ^ (N/2))) -
        (diagonalTrace (pair δ 0 ^ (N/2)) - diagonalTrace (pair δ (-u) ^ (N/2)))‖ ≤ curvatureBound a t*u^2 := by
  let M := smoothSize a
  intro N δ u hN hd hu hl hT hv
  let j := N/4
  let k := N/2-j
  have hj : N ≤ 6*j := by unfold j; omega
  have hk : N ≤ 6*k := by unfold k j; omega
  have hj' : j ≤ N := by unfold j; omega
  have hk' : k ≤ N := by unfold k; omega
  have h₁ (v : ℝ) := (smooth_half (j := j) ha hd hu hl (by omega) (by omega) v).1
  have h₂ (v : ℝ) := (smooth_half (j := k) ha hd hu hl (by omega) (by omega) v).1
  have hx (v : ℝ) (h : |v| ≤ 1) :
      ‖form (pair δ v ^ j - pair δ 0 ^ j) (pair δ v ^ k - pair δ 0 ^ k)‖ ≤
      (2*M*(28*t))^2*v^2 := by
    have hh := smooth_increment ha hN hd hu hl hT hj hj' h
    refine (((h₁ v).closedSub (h₁ 0)).schwarz ((h₂ v).closedSub (h₂ 0))).trans
      ((mul_le_mul hh (smooth_increment ha hN hd hu hl hT hk hk' h) (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans hh)).trans_eq ?_)
    rw [← sq, mul_pow, mul_pow (28*t), sq_abs]
    unfold M
    ring
  have hn := hx (-u) (by rwa [abs_neg])
  rw [neg_sq] at hn
  have hpow (v : ℝ) : diagonalTrace (pair δ v ^ (N/2)) =
      form (pair δ v ^ j) (pair δ v ^ k) := by
    rw [show N/2 = j+k by unfold k j; omega, pow_add]
    rfl
  simp only [hpow]
  rw [form_central (h₁ _) (h₁ _) (h₁ _) (h₂ _) (h₂ _) (h₂ _)]
  have hL := (smooth_form ha hN hd hu hl hk _).1.trans (mul_le_mul_of_nonneg_left
    (pair_pow_central hd hu hv hj' hT) (sq_nonneg _))
  have hR := (smooth_form ha hN hd hu hl hj _).2.trans (mul_le_mul_of_nonneg_left
    (pair_pow_central hd hu hv hk' hT) (sq_nonneg _))
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hL hR) (hx u hv))
    hn).trans_eq ?_
  unfold M curvatureBound
  ring

/-- A loop of positive bounded diffusion time has a uniform quadratic
bound on the second difference of its characteristic function. -/
theorem pair_trace_central {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ u : ℝ}, 32 ≤ N → 0 < δ → δ ≤ Real.pi/4 →
      a ≤ N*δ^2 → N*δ^2 ≤ t → |u| ≤ 1 →
      ‖(diagonalTrace (pair δ u ^ (N/2)) - diagonalTrace (pair δ 0 ^ (N/2))) -
        (diagonalTrace (pair δ 0 ^ (N/2)) - diagonalTrace (pair δ (-u) ^ (N/2)))‖ ≤ C*u^2 := by
  have := smooth_pos ha
  exact ⟨curvatureBound a t, by unfold curvatureBound; positivity, pair_trace_explicit ha⟩

/-- At diffusion time t the factor 1/t from smoothing cancels against the
factor t in the second difference. This includes arbitrarily short times. -/
theorem pair_trace_global :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ u : ℝ}, 32 ≤ N → 0 < δ → δ ≤ Real.pi/4 → |u| ≤ 1 →
      ‖(diagonalTrace (pair δ u ^ (N/2)) - diagonalTrace (pair δ 0 ^ (N/2))) -
        (diagonalTrace (pair δ 0 ^ (N/2)) - diagonalTrace (pair δ (-u) ^ (N/2)))‖ ≤
        C*(1+N*δ^2)^2*u^2 := by
  have hg := gap_pos
  refine ⟨(2+448/gap)*9504,by positivity,?_⟩
  intro N δ u hn hd hu hv
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let t := (N:ℝ)*δ^2
  have ht : 0 < t := by unfold t; positivity
  refine (pair_trace_explicit ht hn hd hu le_rfl le_rfl hv).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  calc
    curvatureBound t t = (2*t+448/gap)*(96+9408*t) := by
      unfold curvatureBound smoothSize
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 2 + 448 / (gap*t) by positivity)]
      field_simp
      ring
    _ ≤ ((2+448/gap)*(1+t)) * (9504*(1+t)) := by
      gcongr <;> nlinarith [show 0 ≤ 448/gap*t by positivity]
    _ = _ := by unfold t; ring

end Pendulum.Spherical
