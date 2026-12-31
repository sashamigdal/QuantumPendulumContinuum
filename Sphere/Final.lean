module

public import Sphere.Orbit
public import Sphere.HS
public import Spherical.Smoothing

/-!
# The operator estimates of the spherical walk and its continuum limit

The estimates of §§S38.6–11 are collected into the structure
`Pendulum.Estimates` for the spherical walk in harmonic coordinates. Then
`Pendulum.continuum_limit` applies without analytic hypotheses.

The heat operator at a positive time is Hilbert–Schmidt. For the proof we
run the walk itself with n + 1 pairs of the step √(t/(2(n+1))). Its powers
are bounded in the Hilbert–Schmidt norm and converge on every harmonic.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical Filter Topology
open scoped InnerProductSpace

/-! ### Smoothing -/

/-- A power of the pair is Hilbert–Schmidt, whatever the phases
(Lemmas S38.11(b), S38.12 and S38.16). -/
theorem pair_pow_hs (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) {j : ℕ} (hj : 4 ≤ j) :
    HS (pairOp b δ ^ j) ∧ hsNorm (pairOp b δ ^ j) ≤ 1 + 3 / (j * (gap * δ ^ 2) / 7) := by
  have hf := profile_factor (step δ) δ hδ hd (step_apply δ hδ hd)
  have ht : (profile δ).Tests (2 * j) (pairOp b δ ^ j) :=
    pair_tests hf (U_norm b) (U_norm (-b)) j
  exact (profile δ).tests_hs ht (profile_partial δ hδ j hj)

theorem smooth_const {j : ℕ} {δ a : ℝ} (ha : 0 < a) (h : a ≤ j * δ ^ 2) :
    1 + 3 / (j * (gap * δ ^ 2) / 7) ≤ 1 + 21 / (gap * a) := by
  have hg := gap_pos
  have h1 : 0 < gap * a := mul_pos hg ha
  have h2 : gap * a ≤ j * (gap * δ ^ 2) := by nlinarith
  have e : 3 / (j * (gap * δ ^ 2) / 7) = 21 / (j * (gap * δ ^ 2)) := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [e]
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 21) h1 h2
  linarith

/-! ### The heat operators are Hilbert–Schmidt -/

/-- The step for which n + 1 pairs reach the time t. -/
def dl (t : ℝ) (n : ℕ) : ℝ := Real.sqrt (t / (2 * (n + 1)))

theorem dl_sq {t : ℝ} (ht : 0 < t) (n : ℕ) : dl t n ^ 2 = t / (2 * (n + 1)) :=
  Real.sq_sqrt (by positivity)

theorem dl_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < dl t n := Real.sqrt_pos.mpr (by positivity)

theorem dl_tendsto (t : ℝ) : Tendsto (dl t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => t / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3

theorem dl_clock {t : ℝ} (ht : 0 < t) (n : ℕ) : 2 * (((n + 1 : ℕ) : ℝ) * dl t n ^ 2) = t := by
  rw [dl_sq ht]
  push_cast
  field_simp

/-- The walk with n + 1 pairs of the step `dl t n` converges on every harmonic. -/
theorem pair_pow_column (b : ℝ) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    Tendsto (fun n => (pairOp b (dl t n) ^ (n + 1)) (basis i)) atTop
      (𝓝 (heat b t (basis i))) := by
  have h2 := cV_nonneg 2 b
  have hw := wt_pos (deg i)
  have hcl := cLoc_nonneg (abs_nonneg b) b
  have key : ∀ᶠ n in atTop, ‖(pairOp b (dl t n) ^ (n + 1)) (basis i) - heat b t (basis i)‖ ≤
      ((n + 1 : ℕ) : ℝ) * (cLoc |b| b * (dl t n ^ 2 * dl t n ^ 2) *
        (Real.exp (cV 2 b * t) * wt (deg i) ^ 2)) := by
    filter_upwards [(dl_tendsto t).eventually_le_const
      (show (0 : ℝ) < Real.pi / 4 by positivity)] with n hn
    have hδ := dl_pos ht n
    have hfo : ‖(pairOp b (dl t n) ^ (n + 1)) (heat b (2 * (((0 : ℕ) : ℝ) * dl t n ^ 2)) (basis i)) -
        heat b (2 * (((n + 1 : ℕ) : ℝ) * dl t n ^ 2)) (basis i)‖ ≤
        ((n + 1 : ℕ) : ℝ) * (cLoc |b| b * (dl t n ^ 2 * dl t n ^ 2) *
          (Real.exp (cV 2 b * t) * wt (deg i) ^ 2)) := by
      refine follow_orbit (pairOp_norm b (dl t n))
        (fun j => heat b (2 * ((j : ℝ) * dl t n ^ 2)) (basis i)) (n + 1) (fun j hj => ?_)
      have hs : (0 : ℝ) ≤ 2 * ((j : ℝ) * dl t n ^ 2) := by positivity
      have hle : 2 * ((j : ℝ) * dl t n ^ 2) ≤ t := by
        have hc := dl_clock ht n
        have hjn : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj.le
        nlinarith [mul_le_mul_of_nonneg_right hjn (sq_nonneg (dl t n))]
      have e : 2 * (((j + 1 : ℕ) : ℝ) * dl t n ^ 2) =
          2 * ((j : ℝ) * dl t n ^ 2) + 2 * dl t n ^ 2 := by
        push_cast
        ring
      have hl := local_error (b := b) (B := |b|) (b₀ := b) le_rfl le_rfl hδ hn hs i
      rw [sub_self, abs_zero, add_zero] at hl
      change ‖pairOp b (dl t n) (heat b (2 * ((j : ℝ) * dl t n ^ 2)) (basis i)) -
        heat b (2 * (((j + 1 : ℕ) : ℝ) * dl t n ^ 2)) (basis i)‖ ≤ _
      rw [e]
      refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle h2)) (by positivity)
    have e0 : heat b (2 * (((0 : ℕ) : ℝ) * dl t n ^ 2)) (basis i) = basis i := by
      rw [Nat.cast_zero, zero_mul, mul_zero, heat_zero]
      rfl
    rw [e0, dl_clock ht n] at hfo
    exact hfo
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (cLoc |b| b * (dl t n ^ 2 * dl t n ^ 2) * (Real.exp (cV 2 b * t) * wt (deg i) ^ 2)))
      atTop (𝓝 0) := by
    have e : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (cLoc |b| b * (dl t n ^ 2 * dl t n ^ 2) *
        (Real.exp (cV 2 b * t) * wt (deg i) ^ 2)) =
        (cLoc |b| b * (Real.exp (cV 2 b * t) * wt (deg i) ^ 2) * t ^ 2 / 4) / ((n : ℝ) + 1) := by
      intro n
      rw [dl_sq ht]
      push_cast
      field_simp
      ring
    simp only [e]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key hlim)

/-- The heat operator of the pendulum at a positive time is Hilbert–Schmidt. -/
theorem heat_hs (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HS (heat b t) ∧ hsNorm (heat b t) ≤ 1 + 21 / (gap * (t / 2)) := by
  have hg := gap_pos
  have hM : (0 : ℝ) ≤ 1 + 21 / (gap * (t / 2)) := by positivity
  apply hs_of_sections
  intro N
  apply (pow_le_pow_iff_left₀ (sectionNorm_nonneg _ _) hM (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [sectionNorm_sq]
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range N,
      ‖(pairOp b (dl t n) ^ (n + 1)) (basis i)‖ ^ 2) atTop
      (𝓝 (∑ i ∈ Finset.range N, ‖heat b t (basis i)‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (pair_pow_column b ht i).norm.pow 2
  refine le_of_tendsto hlim ?_
  filter_upwards [(dl_tendsto t).eventually_le_const
    (show (0 : ℝ) < Real.pi / 4 by positivity), eventually_ge_atTop 3] with n hn h3
  obtain ⟨hs, hb⟩ := pair_pow_hs b (dl_pos ht n) hn (show 4 ≤ n + 1 by omega)
  have h1 : ∑ i ∈ Finset.range N, ‖(pairOp b (dl t n) ^ (n + 1)) (basis i)‖ ^ 2 ≤
      hsNorm (pairOp b (dl t n) ^ (n + 1)) ^ 2 := by
    rw [hsNorm_sq hs]
    exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _
  refine h1.trans (pow_le_pow_left₀ (hsNorm_nonneg _) (hb.trans ?_) 2)
  refine smooth_const (by positivity) (le_of_eq ?_)
  have := dl_clock ht n
  linarith

/-! ### The estimates for one arc -/

/-- All the hypotheses on one arc of the spherical walk: the pair against
the free pair, the high degrees, smoothing, the Hilbert–Schmidt property of
the heat operator, continuity of its orbits and the defect of one pair. -/
def sphereEstimates {P R : ℕ → Op} {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ}
    (hP : ∀ᶠ n in atTop, P n = pairOp (b n) (δ n))
    (hR : ∀ᶠ n in atTop, R n = step (δ n) ^ 2) (ht : 0 < t) (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    Estimates sphereCalc heat P R r δ b t b₀ where
  c := cPair (|b₀| + 1)
  g := gap
  M := 1 + 21 / (gap * (t / 8))
  hc := cPair_nonneg (by positivity)
  hg := gap_pos
  hM := by
    have := gap_pos
    positivity
  pair := by
    filter_upwards [hpos, hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity),
      hb.abs.eventually_le_const (lt_add_one |b₀|), hP, hR] with n h1 h2 h3 h4 h5
    rw [h4, h5]
    exact ⟨pairOp_norm _ _, by rw [sq]; exact norm_mul_le_one (step_norm _) (step_norm _),
      pair_norm h3 h1 h2⟩
  free := fun L hL => ((step_free δ hd hpos L hL).and hR).mono fun n ⟨⟨u, h1, h2, h3⟩, h4⟩ =>
    ⟨u, h1, h2, fun k => by rw [h4]; exact h3 k⟩
  smoothing := by
    filter_upwards [hpos, hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity),
      (pairs_grow ht hd clock).eventually_ge_atTop 8,
      clock.eventually (lt_mem_nhds (show t / 2 < t by linarith)), hP] with n h1 h2 h3 h4 h5
    intro j hj
    rw [h5]
    obtain ⟨hs, hn⟩ := pair_pow_hs (b n) h1 h2 (show 4 ≤ j by omega)
    refine ⟨hs, hn.trans (smooth_const (by positivity) ?_)⟩
    have hr : (r n : ℝ) ≤ 2 * j := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (δ n))]
  heat := (heat_hs b₀ ht).1
  initial := fun i => by
    rw [heat_zero]
    rfl
  continuous := fun i => heat_continuousAt b₀ ht i
  localError := fun i =>
    ⟨cLoc (|b₀| + 1) b₀ * (Real.exp (cV 2 b₀ * (t + 1)) * wt (deg i) ^ 2), by
      have := cLoc_nonneg (show 0 ≤ |b₀| + 1 by positivity) b₀
      have := wt_pos (deg i)
      positivity, by
      filter_upwards [hpos, hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity),
        hb.abs.eventually_le_const (lt_add_one |b₀|),
        clock.eventually (gt_mem_nhds (show t < t + 1 by linarith)), hP] with n h1 h2 h3 h4 h5
      intro j hj
      rw [h5]
      have hcl := cLoc_nonneg (show 0 ≤ |b₀| + 1 by positivity) b₀
      have hw := wt_pos (deg i)
      have hs : (0 : ℝ) ≤ 2 * ((j : ℝ) * δ n ^ 2) := by positivity
      have hle : 2 * ((j : ℝ) * δ n ^ 2) ≤ t + 1 := by
        have hjr : (j : ℝ) ≤ r n := by exact_mod_cast hj.le
        nlinarith [mul_le_mul_of_nonneg_right hjr (sq_nonneg (δ n))]
      have e : 2 * (((j + 1 : ℕ) : ℝ) * δ n ^ 2) = 2 * ((j : ℝ) * δ n ^ 2) + 2 * δ n ^ 2 := by
        push_cast
        ring
      have hl := local_error (b₀ := b₀) h3 (le_add_of_nonneg_right zero_le_one) h1 h2 hs i
      change ‖pairOp (b n) (δ n) (heat b₀ (2 * ((j : ℝ) * δ n ^ 2)) (basis i)) -
        heat b₀ (2 * (((j + 1 : ℕ) : ℝ) * δ n ^ 2)) (basis i)‖ ≤ _
      rw [e]
      calc _ ≤ cLoc (|b₀| + 1) b₀ * (δ n ^ 2 * (δ n ^ 2 + |b n - b₀|)) *
            (Real.exp (cV 2 b₀ * (2 * ((j : ℝ) * δ n ^ 2))) * wt (deg i) ^ 2) := hl
        _ ≤ cLoc (|b₀| + 1) b₀ * (δ n ^ 2 * (δ n ^ 2 + |b n - b₀|)) *
            (Real.exp (cV 2 b₀ * (t + 1)) * wt (deg i) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hle (cV_nonneg 2 b₀))) (by positivity)) (by positivity)
        _ = _ := by ring⟩

/-! ### The free trace -/

theorem heat_zero_summable {s : ℝ} (hs : 0 < s) :
    Summable fun i : ℕ => Real.exp (-(s * lam (deg i))) := by
  have h := (heat_hs 0 (half_pos hs)).1
  refine h.congr fun i => ?_
  rw [heat_zero_basis (half_pos hs).le, norm_smul, basis_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
  congr 1
  ring

/-- The limiting free trace is ∑ (2l+1) exp(−ξ² l(l+1)/4), a sum of
positive terms. In particular it does not vanish. -/
theorem heatTrace_zero {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatTrace sphereCalc heat x ξ 0 =
      ((∑' i : ℕ, Real.exp (-(ξ ^ 2 * lam (deg i))) : ℝ) : ℂ) := by
  have t₁ : 0 < ξ ^ 2 * x := by positivity
  have t₂ : 0 < ξ ^ 2 * (1 - x) := mul_pos (by positivity) (sub_pos.mpr hy)
  change trForm (heat (0 / (2 * x)) (ξ ^ 2 * x))
    (heat (-0 / (2 * (1 - x))) (ξ ^ 2 * (1 - x))) = _
  rw [neg_zero, zero_div, zero_div, trForm, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [heat_zero_basis t₂.le, map_smul, heat_zero_basis t₁.le, smul_smul]
  change ((Real.exp _ : ℝ) : ℂ) * ((Real.exp _ : ℝ) : ℂ) * basis i i = _
  rw [basis_apply, ite_eq_left rfl, mul_one, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem heatTrace_zero_ne {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatTrace sphereCalc heat x ξ 0 ≠ 0 := by
  rw [heatTrace_zero hx hy hξ]
  have hsum := heat_zero_summable (show 0 < ξ ^ 2 by positivity)
  have hpos : 0 < ∑' i : ℕ, Real.exp (-(ξ ^ 2 * lam (deg i))) :=
    hsum.tsum_pos (fun i => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  exact_mod_cast hpos.ne'

/-! ### The two arcs -/

/-- The trace of the walk of N steps with marks m steps apart, split at the
marks. The field is h N/(2m cos(δ/2)) on the first arc and
−h N/(2(N−m) cos(δ/2)) on the second one. For odd m each arc leaves one
step, and the two spare steps form the join. -/
def walkTrace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) : ℂ :=
  trForm (pairOp (field N m δ h n) (δ n) ^ (m n / 2))
    ((if m n % 2 = 0 then 1 else
        (U (field N m δ h n) * step (δ n) * U (-field N m δ h n)) *
          (U (-field N (N - m) δ (-h) n) * step (δ n) * U (field N (N - m) δ (-h) n))) *
      pairOp (field N (N - m) δ (-h) n) (δ n) ^ ((N n - m n) / 2))

/-- The trace of the free walk of N steps, split in the same way. -/
def freeWalkTrace (N m : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) : ℂ :=
  trForm (step (δ n) ^ (2 * (m n / 2))) (step (δ n) ^ (N n - 2 * (m n / 2)))

/-- The pairing Tr[K(h/(2x), ξ²x) K(−h/(2(1−x)), ξ²(1−x))] of the two heat operators. -/
def heatPair (x ξ h₀ : ℝ) : ℂ :=
  trForm (heat (h₀ / (2 * x)) (ξ ^ 2 * x)) (heat (-h₀ / (2 * (1 - x))) (ξ ^ 2 * (1 - x)))

/-- In the scaling of the walk the step is eventually positive. -/
theorem step_eventually_pos {N : ℕ → ℕ} {δ : ℕ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) : ∀ᶠ n in atTop, 0 < δ n := by
  filter_upwards [hs.eventually (lt_mem_nhds hξ)] with n hn
  by_contra hneg
  have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (N n)) (not_lt.mp hneg)
  linarith

/-- Theorem S38.4 for the spherical walk in harmonic coordinates. All the
operator estimates of §§S38.6–11 are proved, so no analytic hypothesis remains. -/
theorem sphere_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (walkTrace N m δ h) atTop (𝓝 (heatPair x ξ h₀)) ∧
    Tendsto (freeWalkTrace N m δ) atTop (𝓝 (heatPair x ξ 0)) ∧
    (∀ᶠ n in atTop, freeWalkTrace N m δ n ≠ 0) ∧
    Tendsto (fun n => walkTrace N m δ h n / freeWalkTrace N m δ n) atTop
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) := by
  have hy' : 0 < 1 - x := sub_pos.mpr hy
  have hm' : Tendsto (fun n => ((N - m) n : ℝ) / N n) atTop (𝓝 (1 - x)) :=
    complement_fraction hN hle hm
  obtain ⟨hd, _, c₁⟩ := arc_scaling hN hx hξ hm hs
  have c₂ := (arc_scaling hN hy' hξ hm' hs).2.2
  have hb₁ := field_limit hN hx hm hd hh
  have hb₂ : Tendsto (field N (N - m) δ (-h)) atTop (𝓝 (-h₀ / (2 * (1 - x)))) :=
    field_limit hN hy' hm' hd hh.neg
  have hpos := step_eventually_pos hξ hs
  have t₁ : 0 < ξ ^ 2 * x := by positivity
  have t₂ : 0 < ξ ^ 2 * (1 - x) := by positivity
  let T : ℕ → Op := fun n => step (δ n)
  let L := gaugeL (field N m δ h) (h₀ / (2 * x)) hb₁
  let R := gaugeR (field N (N - m) δ (-h)) (-h₀ / (2 * (1 - x))) hb₂
  have D₁ : Estimates sphereCalc heat (gaugedPair T L.U L.V) (freePair T) (pairs m) δ
      (field N m δ h) (ξ ^ 2 * x) (h₀ / (2 * x)) :=
    sphereEstimates (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      t₁ hpos hd hb₁ c₁
  have D₂ : Estimates sphereCalc heat (gaugedPair T R.V R.U) (freePair T) (pairs (N - m)) δ
      (field N (N - m) δ (-h)) (ξ ^ 2 * (1 - x)) (-h₀ / (2 * (1 - x))) :=
    sphereEstimates (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      t₂ hpos hd hb₂ c₂
  have F₁ : Estimates sphereCalc heat (freePair T) (freePair T) (pairs m) δ 0 (ξ ^ 2 * x) 0 :=
    sphereEstimates (b := 0) (Eventually.of_forall fun n => (pairOp_zero (δ n)).symm)
      (Eventually.of_forall fun _ => rfl) t₁ hpos hd tendsto_const_nhds c₁
  have F₂ : Estimates sphereCalc heat (freePair T) (freePair T) (pairs (N - m)) δ 0
      (ξ ^ 2 * (1 - x)) 0 :=
    sphereEstimates (b := 0) (Eventually.of_forall fun n => (pairOp_zero (δ n)).symm)
      (Eventually.of_forall fun _ => rfl) t₂ hpos hd tendsto_const_nhds c₂
  have main := continuum_limit hN he hle hx hy hξ hm hs hh (step_mark δ hd) L R D₁ D₂ F₁ F₂
    (heatTrace_zero_ne hx hy hξ)
  have ew : midpointTrace sphereCalc N m T L R = walkTrace N m δ h := by
    funext n
    simp only [midpointTrace, walkTrace, atJoin, decide_eq_true_eq]
    rfl
  rw [ew] at main
  exact main

end Pendulum.Sphere
