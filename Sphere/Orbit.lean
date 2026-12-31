module

public import Sphere.Heat

/-!
# The heat orbits of the harmonics

The orbit s ↦ exp(−s H_b) e of a harmonic e is Lipschitz in time, and one
gauged pair of steps moves it along by the time 2δ² up to an error of the
order δ²(δ² + |b − b₀|). This is the local error of the shorter proof in
§S38.11. Both statements are first proved for the cut generators, with
constants independent of the cutoff, and then passed to the limit.
At zero field the orbit is explicit.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical Filter Topology Set
open scoped InnerProductSpace

/-! ### Continuity in time -/

theorem genB_Wn2 (n : ℕ) (b : ℝ) (y : Modes) :
    ‖genB n (Vp b) (Wn 2 y)‖ ≤ (1 + cV 1 b) * ‖y‖ := by
  have h : Maps 2 0 (genB n (Vp b)) (1 + cV 1 b) := (maps_genB_10 n b).left 1
  exact ((genB n (Vp b) * Wn 2).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h.norm_le (norm_nonneg _))

theorem Kn_lipschitz (n : ℕ) (b : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (i : ℕ) :
    ‖Kn n b s' (basis i) - Kn n b s (basis i)‖ ≤
      (1 + cV 1 b) * (Real.exp (cV 2 b * s') * wt (deg i) ^ 2) * (s' - s) := by
  have h1 := cV_nonneg 1 b
  have h2 := cV_nonneg 2 b
  have hw := wt_pos (deg i)
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => Kn n b u (basis i))
    (fun u _ => (hasDerivAt_ex_apply (genB n (Vp b)) (basis i) u).hasDerivWithinAt)
    (fun u hu => ?_) s' (right_mem_Icc.mpr hss)
  obtain ⟨y, hy, e⟩ := Kn_basis n b (hs.trans hu.1) i
  change ‖genB n (Vp b) (Kn n b u (basis i))‖ ≤ _
  rw [e]
  refine (genB_Wn2 n b y).trans (mul_le_mul_of_nonneg_left (hy.trans ?_) (by linarith))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left hu.2.le h2

/-- The heat orbit of a harmonic is Lipschitz on bounded intervals of time. -/
theorem heat_lipschitz (b : ℝ) {s s' t : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (ht : s' ≤ t) (i : ℕ) :
    ‖heat b s' (basis i) - heat b s (basis i)‖ ≤
      (1 + cV 1 b) * (Real.exp (cV 2 b * t) * wt (deg i) ^ 2) * (s' - s) := by
  have h1 := cV_nonneg 1 b
  have h2 := cV_nonneg 2 b
  have hw := wt_pos (deg i)
  have hl : ‖heat b s' (basis i) - heat b s (basis i)‖ ≤
      (1 + cV 1 b) * (Real.exp (cV 2 b * s') * wt (deg i) ^ 2) * (s' - s) :=
    le_of_tendsto
      ((heat_tendsto b (hs.trans hss) (basis i)).sub (heat_tendsto b hs (basis i))).norm
      (Eventually.of_forall fun n => Kn_lipschitz n b hs hss i)
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht h2)) (by positivity)) (by linarith)

/-- The heat orbit of a harmonic is continuous at positive times. -/
theorem heat_continuousAt (b : ℝ) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    ContinuousAt (fun s => heat b s (basis i)) t := by
  change Tendsto (fun s => heat b s (basis i)) (𝓝 t) (𝓝 (heat b t (basis i)))
  have hg : Tendsto (fun s : ℝ =>
      (1 + cV 1 b) * (Real.exp (cV 2 b * (t + 1)) * wt (deg i) ^ 2) * |s - t|) (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ =>
        (1 + cV 1 b) * (Real.exp (cV 2 b * (t + 1)) * wt (deg i) ^ 2) * |s - t| := by fun_prop
    simpa using hc.tendsto t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg)
  filter_upwards [Ioo_mem_nhds (show t / 2 < t by linarith) (show t < t + 1 by linarith)]
    with s hs
  rcases le_total s t with h | h
  · have hl := heat_lipschitz b (by linarith [hs.1] : 0 ≤ s) h (by linarith : t ≤ t + 1) i
    rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]
    exact hl
  · have hl := heat_lipschitz b ht.le h hs.2.le i
    rw [abs_of_nonneg (by linarith)]
    exact hl

/-! ### One pair along the orbit -/

/-- The constant of the defect of one pair. -/
def cLoc (B b₀ : ℝ) : ℝ :=
  cCons B + 3 + 4 * ((1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * 2)) + 5 / 4 * B

theorem cLoc_nonneg {B : ℝ} (hB : 0 ≤ B) (b₀ : ℝ) : 0 ≤ cLoc B b₀ := by
  have := cCons_nonneg hB
  have := cV_nonneg 1 b₀
  have := cV_nonneg 2 b₀
  unfold cLoc
  positivity

/-- The pair against the cut heat operator on vectors with two orders of smoothness. -/
theorem defect_cut {b B δ b₀ : ℝ} (hb : |b| ≤ B) (hb₀ : |b₀| ≤ B) (hδ : 0 < δ)
    (hd : δ ≤ Real.pi / 4) (n : ℕ) :
    ‖(pairOp b δ - Kn n b₀ (2 * δ ^ 2)) * Wn 2‖ ≤
      cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) + 3 / wt n := by
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  have hd1 := delta_le_one hd
  have hτ : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hτ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hd1
  have hw := wt_pos n
  have ha := abs_nonneg (b - b₀)
  have e : pairOp b δ - Kn n b₀ (2 * δ ^ 2) =
      (pairOp b δ - step δ ^ 2 + Wv b δ) + (step δ ^ 2 - 1 + ((2 * δ ^ 2 : ℝ) : ℂ) • LamN n) -
        (Kn n b₀ (2 * δ ^ 2) - 1 - ((2 * δ ^ 2 : ℝ) : ℂ) • genB n (Vp b₀)) +
          ((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b) := by
    unfold Wv genB
    simp only [smul_neg, smul_add, smul_sub]
    abel
  have t1 := pair_cons hb hδ hd
  have t2 := free_cons hδ hd n
  have t3 : ‖(Kn n b₀ (2 * δ ^ 2) - 1 - ((2 * δ ^ 2 : ℝ) : ℂ) • genB n (Vp b₀)) * Wn 2‖ ≤
      4 * ((1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * 2)) * δ ^ 4 := by
    have h0 := Kn_taylor n b₀ (show (0 : ℝ) ≤ 2 * δ ^ 2 by positivity)
    have hk : 0 ≤ (1 + cV 1 b₀) * (1 + cV 2 b₀) := by
      have := cV_nonneg 1 b₀
      have := cV_nonneg 2 b₀
      positivity
    have hexp : Real.exp (cV 0 b₀ * (2 * δ ^ 2)) ≤ Real.exp (cV 0 b₀ * 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (cV_nonneg 0 b₀))
    calc _ ≤ (1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * (2 * δ ^ 2)) * (2 * δ ^ 2) *
          (2 * δ ^ 2) := h0
      _ = (1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * (2 * δ ^ 2)) * (4 * δ ^ 4) := by ring
      _ ≤ (1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * 2) * (4 * δ ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hk) (by positivity)
      _ = _ := by ring
  have t4 : ‖((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b) * Wn 2‖ ≤ 5 / 4 * B * (δ ^ 2 * |b - b₀|) := by
    have h1 : ‖((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b)‖ ≤
        2 * δ ^ 2 * (|b₀ ^ 2 - b ^ 2| * (5 / 16)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Vp_sub_norm b₀ b) (by positivity)
    have h2 : |b₀ ^ 2 - b ^ 2| ≤ 2 * B * |b - b₀| := by
      have e2 : b₀ ^ 2 - b ^ 2 = (b₀ + b) * (b₀ - b) := by ring
      rw [e2, abs_mul, abs_sub_comm b₀ b]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 hτ
    calc ‖((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b) * Wn 2‖
        ≤ ‖((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b)‖ * ‖Wn 2‖ := norm_mul_le _ _
      _ ≤ 2 * δ ^ 2 * (|b₀ ^ 2 - b ^ 2| * (5 / 16)) * 1 :=
        mul_le_mul h1 (Wn_norm 2) (norm_nonneg _) (by positivity)
      _ ≤ 5 / 4 * B * (δ ^ 2 * |b - b₀|) := by linarith
  have tri : ‖(pairOp b δ - Kn n b₀ (2 * δ ^ 2)) * Wn 2‖ ≤
      ‖(pairOp b δ - step δ ^ 2 + Wv b δ) * Wn 2‖ +
        ‖(step δ ^ 2 - 1 + ((2 * δ ^ 2 : ℝ) : ℂ) • LamN n) * Wn 2‖ +
        ‖(Kn n b₀ (2 * δ ^ 2) - 1 - ((2 * δ ^ 2 : ℝ) : ℂ) • genB n (Vp b₀)) * Wn 2‖ +
        ‖((2 * δ ^ 2 : ℝ) : ℂ) • (Vp b₀ - Vp b) * Wn 2‖ := by
    rw [e, add_mul, sub_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  have h3 : (1 + 2 * δ ^ 2) / wt n ≤ 3 / wt n := div_le_div_of_nonneg_right (by linarith) hw.le
  have hcC := cCons_nonneg hB
  have hkE : 0 ≤ (1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * 2) := by
    have := cV_nonneg 1 b₀
    have := cV_nonneg 2 b₀
    positivity
  refine tri.trans ?_
  unfold cLoc
  generalize (1 + cV 1 b₀) * (1 + cV 2 b₀) * Real.exp (cV 0 b₀ * 2) = kE at t3 hkE ⊢
  generalize cCons B = cC at t1 hcC ⊢
  have hD : 0 ≤ δ ^ 2 * |b - b₀| := mul_nonneg hτ ha
  have hQ : (0 : ℝ) ≤ δ ^ 4 := by positivity
  have e4 : δ ^ 2 * (δ ^ 2 + |b - b₀|) = δ ^ 4 + δ ^ 2 * |b - b₀| := by ring
  rw [e4]
  nlinarith [mul_nonneg hB hQ, mul_nonneg hcC hD, mul_nonneg hkE hD]

/-- The defect of one pair on the heat orbit of a harmonic (§S38.11, the shorter way). -/
theorem local_error {b B δ b₀ : ℝ} (hb : |b| ≤ B) (hb₀ : |b₀| ≤ B) (hδ : 0 < δ)
    (hd : δ ≤ Real.pi / 4) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ‖pairOp b δ (heat b₀ s (basis i)) - heat b₀ (s + 2 * δ ^ 2) (basis i)‖ ≤
      cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) * (Real.exp (cV 2 b₀ * s) * wt (deg i) ^ 2) := by
  have hτ : (0 : ℝ) ≤ 2 * δ ^ 2 := by positivity
  have key : ∀ n, ‖pairOp b δ (Kn n b₀ s (basis i)) - Kn n b₀ (s + 2 * δ ^ 2) (basis i)‖ ≤
      (cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) + 3 / wt n) *
        (Real.exp (cV 2 b₀ * s) * wt (deg i) ^ 2) := by
    intro n
    obtain ⟨y, hy, e⟩ := Kn_basis n b₀ hs i
    have e2 : Kn n b₀ (s + 2 * δ ^ 2) (basis i) =
        Kn n b₀ (2 * δ ^ 2) (Kn n b₀ s (basis i)) := by
      rw [add_comm, Kn_add]
      rfl
    rw [e2, e]
    have h1 := ((pairOp b δ - Kn n b₀ (2 * δ ^ 2)) * Wn 2).le_opNorm y
    have h2 := defect_cut hb hb₀ hδ hd (b₀ := b₀) n
    have h3 : (0 : ℝ) ≤ cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) + 3 / wt n :=
      (norm_nonneg _).trans h2
    calc ‖pairOp b δ (Wn 2 y) - Kn n b₀ (2 * δ ^ 2) (Wn 2 y)‖
        = ‖((pairOp b δ - Kn n b₀ (2 * δ ^ 2)) * Wn 2) y‖ := rfl
      _ ≤ ‖(pairOp b δ - Kn n b₀ (2 * δ ^ 2)) * Wn 2‖ * ‖y‖ := h1
      _ ≤ _ := mul_le_mul h2 hy (norm_nonneg _) h3
  have hl : Tendsto
      (fun n => ‖pairOp b δ (Kn n b₀ s (basis i)) - Kn n b₀ (s + 2 * δ ^ 2) (basis i)‖) atTop
      (𝓝 ‖pairOp b δ (heat b₀ s (basis i)) - heat b₀ (s + 2 * δ ^ 2) (basis i)‖) :=
    ((((pairOp b δ).continuous.tendsto _).comp (heat_tendsto b₀ hs (basis i))).sub
      (heat_tendsto b₀ (add_nonneg hs hτ) (basis i))).norm
  have hr : Tendsto (fun n => (cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) + 3 / wt n) *
      (Real.exp (cV 2 b₀ * s) * wt (deg i) ^ 2)) atTop
      (𝓝 (cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) *
        (Real.exp (cV 2 b₀ * s) * wt (deg i) ^ 2))) := by
    have h0 : Tendsto (fun n => 3 / wt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop wt_tendsto
    simpa using (tendsto_const_nhds.add h0).mul_const (Real.exp (cV 2 b₀ * s) * wt (deg i) ^ 2)
  exact le_of_tendsto_of_tendsto' hl hr key

/-! ### The orbit at zero field -/

theorem Vp_zero : Vp 0 = 0 := by
  unfold Vp
  simp

theorem dgd_basis {f : ℕ → ℝ} (hf : BddR f) (i : ℕ) :
    dgd f (basis i) = ((f (deg i) : ℝ) : ℂ) • basis i := by
  apply lp.ext
  funext j
  rw [dgd_apply hf]
  change _ = ((f (deg i) : ℝ) : ℂ) * basis i j
  rw [basis_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem genB_zero_basis (n i : ℕ) :
    genB n (Vp 0) (basis i) = ((-min (lam (deg i)) (lam n) : ℝ) : ℂ) • basis i := by
  rw [Vp_zero]
  change -(LamN n (basis i) + (0 : Op) (basis i)) = _
  rw [LamN, dgd_basis (lamN_bddR n), zero_apply, add_zero, Complex.ofReal_neg, neg_smul]

/-- At zero field the heat operator multiplies the harmonics of degree l by exp(−s l(l+1)/4). -/
theorem heat_zero_basis {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    heat 0 s (basis i) = ((Real.exp (-(s * lam (deg i))) : ℝ) : ℂ) • basis i := by
  refine tendsto_nhds_unique (heat_tendsto 0 hs (basis i)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (deg i)] with n hn
  change _ = ex (genB n (Vp 0)) s (basis i)
  rw [ex_eigen (genB_zero_basis n i) s, min_eq_left (lam_mono hn), mul_neg]

end Pendulum.Sphere
