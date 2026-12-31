module

public import Sphere.Block
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The heat operators of the spherical pendulum

H_b = −Δ/4 + (b²/16) sin² Θ is the sum of the unbounded diagonal operator
λ and a bounded potential. We cut λ at the degree n, where it becomes
min(λ, λₙ), take the exponential of the resulting bounded generator and
let n tend to infinity. On the weighted spaces the cut heat operators
are bounded uniformly in n, which gives the strong limit, its regularity
on the harmonics and the second-order expansion at small times.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical Filter Topology Set
open scoped InnerProductSpace

/-- The generator of the free heat flow, cut at the degree n. -/
def LamN (n : ℕ) : Op := dgd fun l => min (lam l) (lam n)

theorem lam_mono {l m : ℕ} (h : l ≤ m) : lam l ≤ lam m := by
  have := wt_mono h
  unfold wt at this
  linarith

theorem lamN_bddR (n : ℕ) : BddR fun l => min (lam l) (lam n) :=
  ⟨lam n, fun l => by
    rw [abs_of_nonneg (le_min (lam_nonneg l) (lam_nonneg n))]
    exact min_le_right _ _⟩

theorem LamN_comm (n k : ℕ) : LamN n * Wn k = Wn k * LamN n :=
  dgd_comm (lamN_bddR n) (wn_bddR k)

theorem re_inner_LamN (n : ℕ) (u : Modes) : 0 ≤ (⟪u, LamN n u⟫_ℂ).re :=
  re_inner_dgd_nonneg (lamN_bddR n) (fun l => le_min (lam_nonneg l) (lam_nonneg n)) u

theorem maps_LamN (n k : ℕ) : Maps (k + 1) k (LamN n) 1 :=
  maps_dgd_gain zero_le_one 1 (lamN_bddR n) (fun l => by
    rw [abs_of_nonneg (le_min (lam_nonneg l) (lam_nonneg n)), one_mul, pow_one]
    exact (min_le_left _ _).trans (lam_le_wt l)) k

/-- The difference of two cut generators is small on smooth vectors. -/
theorem LamN_sub_norm {n m : ℕ} (h : n ≤ m) : ‖(LamN m - LamN n) * Wn 2‖ ≤ 1 / wt n := by
  have e : (LamN m - LamN n) * Wn 2 =
      dgd fun l => (min (lam l) (lam m) - min (lam l) (lam n)) * (wt l ^ 2)⁻¹ := by
    rw [LamN, LamN, dgd_sub (lamN_bddR m) (lamN_bddR n), Wn,
      dgd_mul ((lamN_bddR m).sub (lamN_bddR n)) (wn_bddR 2)]
  rw [e]
  refine dgd_norm_le (by have := wt_pos n; positivity) fun l => ?_
  have hw := wt_pos l
  have hn := wt_pos n
  have hl := lam_nonneg l
  rcases le_or_gt l n with hln | hln
  · rw [min_eq_left (lam_mono (hln.trans h)), min_eq_left (lam_mono hln), sub_self, zero_mul,
      abs_zero]
    positivity
  · have h1 : lam n ≤ lam l := lam_mono hln.le
    have h2 : 0 ≤ min (lam l) (lam m) - min (lam l) (lam n) := by
      rw [min_eq_right h1]
      exact sub_nonneg.mpr (le_min h1 (lam_mono h))
    have h3 : min (lam l) (lam m) - min (lam l) (lam n) ≤ wt l := by
      have := min_le_left (lam l) (lam m)
      have := lam_nonneg n
      rw [min_eq_right h1]
      unfold wt
      linarith
    rw [abs_of_nonneg (mul_nonneg h2 (inv_nonneg.mpr (by positivity)))]
    have h4 : wt n ≤ wt l := wt_mono hln.le
    calc (min (lam l) (lam m) - min (lam l) (lam n)) * (wt l ^ 2)⁻¹
        ≤ wt l * (wt l ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (by positivity))
      _ = 1 / wt l := by field_simp
      _ ≤ 1 / wt n := one_div_le_one_div_of_le hn h4

/-! ### The potential on the weighted spaces -/

/-- Norm of the potential on the k-th weighted space. -/
def cV (k : ℕ) (b : ℝ) : ℝ := b ^ 2 / 16 * (1 + (2 ^ k + 1) * (2 ^ k + 1))

theorem cV_nonneg (k : ℕ) (b : ℝ) : 0 ≤ cV k b := by
  unfold cV
  positivity

theorem maps_Vp (k : ℕ) (b : ℝ) : Maps k k (Vp b) (cV k b) := by
  have h := ((Maps.one k).sub ((maps_Jop k).mul (maps_Jop k))).rsmul (b ^ 2 / 16)
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 16)] at h

theorem Vp_norm (b : ℝ) : ‖Vp b‖ ≤ cV 0 b := (maps_Vp 0 b).norm_le_zero

theorem Vp_sub_norm (b b' : ℝ) : ‖Vp b - Vp b'‖ ≤ |b ^ 2 - b' ^ 2| * (5 / 16) := by
  have e : Vp b - Vp b' = (((b ^ 2 - b' ^ 2) / 16 : ℝ) : ℂ) • (1 - Jop * Jop) := by
    unfold Vp
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  have h1 : ‖(1 : Op) - Jop * Jop‖ ≤ 5 := by
    have h2 : ‖Jop * Jop‖ ≤ 2 * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul Jop_norm Jop_norm (norm_nonneg _) (by norm_num))
    exact (norm_sub_le _ _).trans (by linarith [one_norm_le])
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [abs_nonneg (b ^ 2 - b' ^ 2), norm_nonneg ((1 : Op) - Jop * Jop)]

/-! ### The cut heat operators -/

/-- The cut generator with a bounded perturbation B, with the sign of the heat equation. -/
def genB (n : ℕ) (B : Op) : Op := -(LamN n + B)

/-- The cut heat operator exp(−s(min(λ, λₙ) + V_b)). -/
def Kn (n : ℕ) (b s : ℝ) : Op := ex (genB n (Vp b)) s

theorem re_inner_genB (n : ℕ) (B : Op) (u : Modes) :
    (⟪u, genB n B u⟫_ℂ).re ≤ ‖B‖ * ‖u‖ ^ 2 := by
  have h1 := re_inner_LamN n u
  have h2 := re_inner_le_opNorm (-B) u
  rw [norm_neg] at h2
  have e : ⟪u, genB n B u⟫_ℂ = -⟪u, LamN n u⟫_ℂ + ⟪u, (-B) u⟫_ℂ := by
    change ⟪u, -(LamN n u + B u)⟫_ℂ = _
    rw [inner_neg_right, inner_add_right, neg_apply, inner_neg_right]
    ring
  rw [e, Complex.add_re, Complex.neg_re]
  linarith

theorem genB_norm (n : ℕ) (B : Op) {s : ℝ} (hs : 0 ≤ s) :
    ‖ex (genB n B) s‖ ≤ Real.exp (‖B‖ * s) :=
  ex_norm_le_of_re (re_inner_genB n B) hs

theorem genB_semiconj (n : ℕ) {B B' : Op} {k : ℕ} (h : B * Wn k = Wn k * B') :
    genB n B * Wn k = Wn k * genB n B' := by
  unfold genB
  rw [neg_mul, add_mul, LamN_comm, h, mul_neg, mul_add]

theorem Kn_zero (n : ℕ) (b : ℝ) : Kn n b 0 = 1 := ex_zero _

theorem Kn_add (n : ℕ) (b s t : ℝ) : Kn n b (s + t) = Kn n b s * Kn n b t := ex_add _ _ _

theorem Kn_norm (n : ℕ) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖Kn n b s‖ ≤ Real.exp (cV 0 b * s) :=
  (genB_norm n (Vp b) hs).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Vp_norm b) hs))

/-- The cut heat operators preserve the weighted spaces uniformly in the cutoff. -/
theorem maps_Kn (k n : ℕ) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Maps k k (Kn n b s) (Real.exp (cV k b * s)) := by
  obtain ⟨V', hV, eV⟩ := maps_Vp k b
  exact ⟨ex (genB n V') s, (genB_norm n V' hs).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hV hs)), ex_semiconj (genB_semiconj n eV) s⟩

theorem maps_genB_10 (n : ℕ) (b : ℝ) : Maps 1 0 (genB n (Vp b)) (1 + cV 1 b) :=
  ((maps_LamN n 0).add ((maps_Vp 1 b).right 1)).neg

theorem maps_genB_21 (n : ℕ) (b : ℝ) : Maps 2 1 (genB n (Vp b)) (1 + cV 2 b) :=
  ((maps_LamN n 1).add ((maps_Vp 2 b).right 1)).neg

/-- Comparison of two cutoffs on smooth vectors. -/
theorem Kn_sub_norm {n m : ℕ} (h : n ≤ m) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(Kn m b s - Kn n b s) * Wn 2‖ ≤
      Real.exp ((cV 0 b + cV 2 b) * s) / wt n * s := by
  have hw := wt_pos n
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have key : ‖ex (genB n (Vp b)) s (Wn 2 z) - ex (genB m (Vp b)) s (Wn 2 z)‖ ≤
      (Real.exp ((cV 0 b + cV 2 b) * s) / wt n * ‖z‖) * s := by
    apply ex_sub_ex_le hs
    intro u hu
    obtain ⟨K', hK', eK⟩ := maps_Kn 2 m b hu.1
    have e1 : ex (genB m (Vp b)) u (Wn 2 z) = Wn 2 (K' z) := by
      have := congrArg (fun A : Op => A z) eK
      exact this
    have e2 : genB n (Vp b) - genB m (Vp b) = LamN m - LamN n := by
      unfold genB
      abel
    rw [e1, e2]
    have h1 : ‖(LamN m - LamN n) (Wn 2 (K' z))‖ ≤ 1 / wt n * (Real.exp (cV 2 b * u) * ‖z‖) := by
      have h2 := ((LamN m - LamN n) * Wn 2).le_opNorm (K' z)
      have h3 := K'.le_opNorm z
      have h4 := LamN_sub_norm h
      have h5 : (0 : ℝ) ≤ 1 / wt n := by positivity
      calc _ ≤ ‖(LamN m - LamN n) * Wn 2‖ * ‖K' z‖ := h2
        _ ≤ 1 / wt n * (Real.exp (cV 2 b * u) * ‖z‖) :=
          mul_le_mul h4 (h3.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)))
            (norm_nonneg _) h5
    have h6 := Kn_norm n b (sub_nonneg.mpr hu.2)
    have h7 := (ex (genB n (Vp b)) (s - u)).le_opNorm ((LamN m - LamN n) (Wn 2 (K' z)))
    have h8 : Real.exp (cV 0 b * (s - u)) * Real.exp (cV 2 b * u) ≤
        Real.exp ((cV 0 b + cV 2 b) * s) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [cV_nonneg 0 b, cV_nonneg 2 b, hu.1, hu.2]
    calc _ ≤ ‖ex (genB n (Vp b)) (s - u)‖ * ‖(LamN m - LamN n) (Wn 2 (K' z))‖ := h7
      _ ≤ Real.exp (cV 0 b * (s - u)) * (1 / wt n * (Real.exp (cV 2 b * u) * ‖z‖)) :=
        mul_le_mul h6 h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (cV 0 b * (s - u)) * Real.exp (cV 2 b * u) / wt n * ‖z‖ := by ring
      _ ≤ Real.exp ((cV 0 b + cV 2 b) * s) / wt n * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact div_le_div_of_nonneg_right h8 hw.le
  change ‖Kn m b s (Wn 2 z) - Kn n b s (Wn 2 z)‖ ≤ _
  rw [norm_sub_rev]
  refine key.trans (le_of_eq ?_)
  ring

/-! ### The strong limit -/

theorem highModes_tendsto (v : Modes) : Tendsto (fun L => highModes L v) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun i => ‖v i‖ ^ 2
  have hf : Summable f := (parseval v).summable
  have e : ∀ L, ‖highModes L v‖ ^ 2 = ∑' k, f (k + L * L) := by
    intro L
    have hg : ∀ i, ‖highModes L v i‖ ^ 2 = if i < L * L then 0 else f i := fun i => by
      rw [highModes_apply]
      split_ifs <;> simp [f]
    have hs := parseval (highModes L v)
    rw [← hs.tsum_eq, ← Summable.sum_add_tsum_nat_add (L * L) hs.summable]
    have z : ∑ i ∈ Finset.range (L * L), ‖highModes L v i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hg, ite_eq_left (Finset.mem_range.mp hi)]
    rw [z, zero_add]
    exact tsum_congr fun k => by rw [hg, ite_eq_right (by omega)]
  have h1 : Tendsto (fun L : ℕ => ∑' k, f (k + L * L)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add f).comp (tendsto_atTop_mono (fun L => Nat.le_mul_self L) tendsto_id)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun L => ?_
  rw [← e L, Real.sqrt_sq (norm_nonneg _)]

/-- Vectors with two orders of smoothness are dense. -/
theorem dense_Wn (v : Modes) {ε : ℝ} (hε : 0 < ε) : ∃ z : Modes, ‖v - Wn 2 z‖ < ε := by
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp (highModes_tendsto v)).eventually
    (gt_mem_nhds hε)
  obtain ⟨L, hL⟩ := h.exists
  have hb : BddR fun l => if l < L then wt l ^ 2 else 0 :=
    ⟨wt L ^ 2, fun l => by
      change |(if l < L then wt l ^ 2 else 0)| ≤ wt L ^ 2
      split_ifs with hl
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (wt_pos l).le (wt_mono hl.le) 2
      · rw [abs_zero]
        exact sq_nonneg _⟩
  refine ⟨dgd (fun l => if l < L then wt l ^ 2 else 0) v, ?_⟩
  have e : Wn 2 (dgd (fun l => if l < L then wt l ^ 2 else 0) v) = lowModes L v := by
    apply lp.ext
    funext i
    rw [Wn_apply, dgd_apply hb, lowModes_apply]
    have hiff : deg i < L ↔ i < L * L := Nat.sqrt_lt
    by_cases hl : deg i < L
    · rw [ite_eq_left hl, ite_eq_left (hiff.mp hl), ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 (wt_pos (deg i)).ne'), Complex.ofReal_one, one_mul]
    · rw [ite_eq_right hl, ite_eq_right (fun h => hl (hiff.mpr h)), Complex.ofReal_zero, zero_mul,
        mul_zero]
  rw [e]
  have e2 : v - lowModes L v = highModes L v := rfl
  rw [e2]
  exact hL

theorem cauchy_of_dense {T : ℕ → Op} {M : ℝ} (hM : ∀ n, ‖T n‖ ≤ M)
    (hc : ∀ z : Modes, CauchySeq fun n => T n (Wn 2 z)) (v : Modes) :
    CauchySeq fun n => T n v := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨z, hz⟩ := dense_Wn v (show 0 < ε / (3 * (M + 1)) by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc z) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 : ∀ k, ‖T k (v - Wn 2 z)‖ ≤ M * (ε / (3 * (M + 1))) := fun k =>
    ((T k).le_opNorm _).trans (mul_le_mul (hM k) hz.le (norm_nonneg _) hM0)
  have h3 : M * (ε / (3 * (M + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e : T m v - T n v =
      T m (v - Wn 2 z) + (T m (Wn 2 z) - T n (Wn 2 z)) - T n (v - Wn 2 z) := by
    simp only [map_sub]
    abel
  rw [e]
  calc _ ≤ ‖T m (v - Wn 2 z) + (T m (Wn 2 z) - T n (Wn 2 z))‖ + ‖T n (v - Wn 2 z)‖ :=
        norm_sub_le _ _
    _ ≤ ‖T m (v - Wn 2 z)‖ + ‖T m (Wn 2 z) - T n (Wn 2 z)‖ + ‖T n (v - Wn 2 z)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith [h2 m, h2 n]

theorem wt_tendsto : Tendsto (fun n : ℕ => wt n) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_div_const
    (by norm_num : (0 : ℝ) < 4))
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold wt lam
  nlinarith

theorem Kn_cauchy (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (v : Modes) : CauchySeq fun n => Kn n b s v := by
  refine cauchy_of_dense (M := Real.exp (cV 0 b * s)) (fun n => Kn_norm n b hs) (fun z => ?_) v
  refine cauchySeq_of_le_tendsto_0
    (fun N => Real.exp ((cV 0 b + cV 2 b) * s) / wt N * s * ‖z‖) ?_ ?_
  · intro n m N hn hm
    have hmain : ∀ {p q : ℕ}, N ≤ p → p ≤ q →
        ‖Kn q b s (Wn 2 z) - Kn p b s (Wn 2 z)‖ ≤
          Real.exp ((cV 0 b + cV 2 b) * s) / wt N * s * ‖z‖ := by
      intro p q hp hpq
      have h1 := ((Kn q b s - Kn p b s) * Wn 2).le_opNorm z
      have h2 := Kn_sub_norm hpq b hs
      have h3 : Real.exp ((cV 0 b + cV 2 b) * s) / wt p ≤
          Real.exp ((cV 0 b + cV 2 b) * s) / wt N :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (wt_pos N) (wt_mono hp)
      calc _ ≤ ‖(Kn q b s - Kn p b s) * Wn 2‖ * ‖z‖ := h1
        _ ≤ Real.exp ((cV 0 b + cV 2 b) * s) / wt N * s * ‖z‖ :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 hs))
            (norm_nonneg _)
    rw [dist_eq_norm]
    rcases le_total n m with h | h
    · rw [norm_sub_rev]
      exact hmain hn h
    · exact hmain hm h
  · have h := (tendsto_const_nhds (x := Real.exp ((cV 0 b + cV 2 b) * s))).div_atTop wt_tendsto
    simpa using (h.mul_const s).mul_const ‖z‖

theorem exists_heat (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : Op, ∀ v, Tendsto (fun n => Kn n b s v) atTop (𝓝 (K v)) := by
  choose f hf using fun v => cauchySeq_tendsto_of_complete (Kn_cauchy b hs v)
  exact ⟨continuousLinearMapOfTendsto (fun n => Kn n b s) (tendsto_pi_nhds.mpr hf), hf⟩

open Classical in
/-- The heat operator exp(−s H_b) of the pendulum: the strong limit of the cut ones.
Where the limit does not exist the value is zero. -/
def heat (b s : ℝ) : Op :=
  if h : ∃ K : Op, ∀ v, Tendsto (fun n => Kn n b s v) atTop (𝓝 (K v)) then h.choose else 0

theorem heat_tendsto (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (v : Modes) :
    Tendsto (fun n => Kn n b s v) atTop (𝓝 (heat b s v)) := by
  rw [heat, dite_eq_left (exists_heat b hs)]
  exact (exists_heat b hs).choose_spec v

theorem heat_zero (b : ℝ) : heat b 0 = 1 := by
  ext1 v
  have h := heat_tendsto b le_rfl v
  simp only [Kn_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem heat_apply_le (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (v : Modes) :
    ‖heat b s v‖ ≤ Real.exp (cV 0 b * s) * ‖v‖ :=
  le_of_tendsto (heat_tendsto b hs v).norm
    (Eventually.of_forall fun n => ((Kn n b s).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Kn_norm n b hs) (norm_nonneg _)))

/-- Each harmonic has two orders of smoothness. -/
theorem basis_eq_Wn (i : ℕ) : basis i = Wn 2 (((wt (deg i) ^ 2 : ℝ) : ℂ) • basis i) := by
  apply lp.ext
  funext j
  rw [Wn_apply]
  change _ = _ * (((wt (deg i) ^ 2 : ℝ) : ℂ) * basis i j)
  rw [basis_apply]
  split_ifs with h
  · rw [h, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ (by have := wt_pos (deg i); positivity),
      Complex.ofReal_one]
  · simp

theorem norm_wt_basis (i : ℕ) : ‖((wt (deg i) ^ 2 : ℝ) : ℂ) • basis i‖ = wt (deg i) ^ 2 := by
  rw [norm_smul, basis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by have := wt_pos (deg i); positivity)]

/-- The orbit of a harmonic under the cut heat operators stays smooth uniformly. -/
theorem Kn_basis (n : ℕ) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∃ y : Modes, ‖y‖ ≤ Real.exp (cV 2 b * s) * wt (deg i) ^ 2 ∧ Kn n b s (basis i) = Wn 2 y := by
  obtain ⟨K', hK', eK⟩ := maps_Kn 2 n b hs
  refine ⟨K' (((wt (deg i) ^ 2 : ℝ) : ℂ) • basis i), ?_, ?_⟩
  · refine (K'.le_opNorm _).trans ?_
    rw [norm_wt_basis]
    exact mul_le_mul_of_nonneg_right hK' (by have := wt_pos (deg i); positivity)
  · conv_lhs => rw [basis_eq_Wn i]
    exact congrArg (fun A : Op => A (((wt (deg i) ^ 2 : ℝ) : ℂ) • basis i)) eK

/-! ### Small times -/

/-- Second-order expansion of the cut heat operator on smooth vectors. -/
theorem Kn_taylor (n : ℕ) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(Kn n b s - 1 - (s : ℂ) • genB n (Vp b)) * Wn 2‖ ≤
      (1 + cV 1 b) * (1 + cV 2 b) * Real.exp (cV 0 b * s) * s * s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (by have := cV_nonneg 0 b; have := cV_nonneg 1 b; have := cV_nonneg 2 b; positivity)
  intro z
  have hXX := ((maps_genB_10 n b).mul (maps_genB_21 n b)).norm_le
  have key := ex_taylor2 (X := genB n (Vp b)) hs (Wn 2 z)
    (C := Real.exp (cV 0 b * s) * ((1 + cV 1 b) * (1 + cV 2 b) * ‖z‖)) (fun u hu => by
      have h1 := (ex (genB n (Vp b)) u).le_opNorm (genB n (Vp b) (genB n (Vp b) (Wn 2 z)))
      have h2 := Kn_norm n b hu.1
      have h3 : Real.exp (cV 0 b * u) ≤ Real.exp (cV 0 b * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (cV_nonneg 0 b))
      have h4 := (genB n (Vp b) * genB n (Vp b) * Wn 2).le_opNorm z
      exact h1.trans (mul_le_mul (h2.trans h3) (h4.trans
        (mul_le_mul_of_nonneg_right hXX (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le))
  have e : ((Kn n b s - 1 - (s : ℂ) • genB n (Vp b)) * Wn 2) z =
      ex (genB n (Vp b)) s (Wn 2 z) - Wn 2 z - s • genB n (Vp b) (Wn 2 z) := by
    change Kn n b s (Wn 2 z) - Wn 2 z - (s : ℂ) • genB n (Vp b) (Wn 2 z) = _
    rw [Complex.coe_smul]
    rfl
  rw [e]
  refine key.trans (le_of_eq ?_)
  ring

/-- The free pair against the cut free generator on smooth vectors. -/
theorem free_cons {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) (n : ℕ) :
    ‖(step δ ^ 2 - 1 + ((2 * δ ^ 2 : ℝ) : ℂ) • LamN n) * Wn 2‖ ≤
      3 * δ ^ 4 + (1 + 2 * δ ^ 2) / wt n := by
  have hp := p_bddR hδ hd
  have hb : BddR fun l => p l δ * p l δ - 1 + 2 * δ ^ 2 * min (lam l) (lam n) :=
    ((hp.mul hp).sub (BddR.const 1)).add ((BddR.const (2 * δ ^ 2)).mul (lamN_bddR n))
  have e : (step δ ^ 2 - 1 + ((2 * δ ^ 2 : ℝ) : ℂ) • LamN n) * Wn 2 =
      dgd fun l => (p l δ * p l δ - 1 + 2 * δ ^ 2 * min (lam l) (lam n)) * (wt l ^ 2)⁻¹ := by
    have e1 : step δ ^ 2 - 1 + ((2 * δ ^ 2 : ℝ) : ℂ) • LamN n =
        dgd fun l => p l δ * p l δ - 1 + 2 * δ ^ 2 * min (lam l) (lam n) := by
      rw [step_eq_dgd hδ hd, sq, dgd_mul hp hp, ← dgd_one, dgd_sub (hp.mul hp) (BddR.const 1),
        LamN, dgd_smul _ (lamN_bddR n),
        dgd_add ((hp.mul hp).sub (BddR.const 1)) ((BddR.const (2 * δ ^ 2)).mul (lamN_bddR n))]
    rw [e1, Wn, dgd_mul hb (wn_bddR 2)]
  rw [e]
  have hn := wt_pos n
  refine dgd_norm_le (by positivity) fun l => ?_
  have hw := wt_pos l
  have hw1 := wt_ge_one l
  rw [← sq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ wt l ^ 2)),
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h4 : (0 : ℝ) ≤ δ ^ 4 := by positivity
  rcases le_or_gt l n with hln | hln
  · rw [min_eq_left (lam_mono hln)]
    have h1 := p_sq_expand hδ hd l
    have h2 : 3 * (1 + lam l) ^ 2 * δ ^ 4 = 3 * δ ^ 4 * wt l ^ 2 := by unfold wt; ring
    have h3 : 0 ≤ (1 + 2 * δ ^ 2) / wt n * wt l ^ 2 := by positivity
    linarith
  · rw [min_eq_right (lam_mono hln.le)]
    have hp1 := abs_le.mp (p_abs_le_one l δ hδ hd)
    have hp2 : p l δ ^ 2 ≤ 1 := by nlinarith
    have hp0 : 0 ≤ p l δ ^ 2 := sq_nonneg _
    have hlam := lam_nonneg n
    have hlw := lam_le_wt n
    have h5 : wt n ≤ wt l := wt_mono hln.le
    have h6 : |p l δ ^ 2 - 1 + 2 * δ ^ 2 * lam n| ≤ (1 + 2 * δ ^ 2) * wt n := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hlam,
        mul_le_mul_of_nonneg_left hlw (sq_nonneg δ), wt_ge_one n]
    have h7 : (1 + 2 * δ ^ 2) * wt n ≤ (1 + 2 * δ ^ 2) / wt n * wt l ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      have : wt n * wt n ≤ wt l ^ 2 := by nlinarith
      nlinarith [sq_nonneg δ]
    nlinarith [mul_nonneg h4 (sq_nonneg (wt l))]

end Pendulum.Sphere
