module

public import Spherical.Rotor
public import Spherical.Schur
public import Spherical.Limit
import Mathlib.Tactic.Module

/-!
# Lower bound for the two-arc heat trace

The polar cosine Z has nonnegative matrix entries in the harmonic basis.
With τ = 2δ² and u = τ b²/16, the contraction (1+u Z²)Tδ²/(1+u) has
the same limiting generator as the gauged pair. Its matrix dominates
exp(−u)Tδ² entry by entry. This gives the Feynman–Kac lower bound of
§S38 directly in harmonic coordinates. The order used below is on
individual complex numbers, with equal imaginary parts.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

private def positivePair (δ b : ℝ) : Op :=
  let u := 2 * δ^2 * (b^2/16)
  (1+u)⁻¹ • (step δ^2 + u • (latitude^2 * step δ^2))

private def positivePairDefect (δ b : ℝ) : Op :=
  (1 + 2 * δ^2 * (b^2/16))⁻¹ • (potential b * step δ^2)

private theorem positivePair_norm (δ b : ℝ) : ‖positivePair δ b‖ ≤ 1 := by
  let u := 2 * δ^2 * (b^2/16)
  have hu : 0 ≤ u := by unfold u; positivity
  have ht := power_bound (step_norm δ) 2
  have hz := power_bound latitude_contraction 2
  have hzt : ‖latitude^2 * step δ^2‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ht)
  change ‖(1+u)⁻¹ • (step δ^2 + u • (latitude^2 * step δ^2))‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  refine (norm_add_le _ _).trans (add_le_add ht ?_)
  rw [norm_smul, Real.norm_of_nonneg hu]
  exact mul_le_of_le_one_right hu hzt

private theorem positivePairDefect_norm (δ b : ℝ) : ‖positivePairDefect δ b‖ ≤ b^2/16 := by
  rw [positivePairDefect, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (by positivity)))).trans ?_
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (power_bound (step_norm _) _)).trans (potential_norm b))

private theorem positivePair_decompose (δ b : ℝ) :
    positivePair δ b = step δ^2 + (2 * δ^2) • positivePairDefect δ b := by
  have h : potential b = (b^2/16) • (latitude^2 - 1 : Op) := by
    rw [potential, ← Complex.coe_smul, ← neg_sub, smul_neg, ← neg_smul]
    push_cast
    rw [neg_div, neg_neg]
  let u := 2 * δ^2 * (b^2/16)
  have hu : 1 + u ≠ 0 := by unfold u; positivity
  change (1+u)⁻¹ • (step δ^2 + u • (latitude^2 * step δ^2)) =
    step δ^2 + (2 * δ^2) • ((1+u)⁻¹ • (potential b * step δ^2))
  rw [inv_smul_eq_iff₀ hu, smul_add, smul_comm (1+u), smul_inv_smul₀ hu,
    h, smul_mul_assoc, sub_mul, one_mul, smul_smul]
  unfold u
  module

private theorem positivePairDefect_limit (b : ℝ) (v : Modes) :
    Tendsto (fun n => positivePairDefect (mesh n) b v) atTop (𝓝 (potential b v)) := by
  have hh : Tendsto (fun n => 2 * mesh n ^ 2 * (b^2/16)) atTop (𝓝 0) := by
    simpa using ((mesh_limit.pow 2).const_mul 2).mul_const (b^2/16)
  have hu := (hh.const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at hu
  have ht : ∀ w : Modes, Tendsto (fun n => step (mesh n) w) atTop (𝓝 ((1:Op) w)) :=
    fun w => (step_strong w).comp mesh_limit
  have ht' := moving_input (F := fun n => step (mesh n))
    (Eventually.of_forall fun n => step_norm (mesh n)) ht (ht v)
  have hs := hu.smul (((potential b).continuous.tendsto _).comp ht')
  rw [one_smul] at hs
  simp only [positivePairDefect, sq (step _), smul_apply, mul_apply_eq_comp]
  exact hs

private theorem positivePair_limit (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Modes) :
    Tendsto (fun n => (positivePair (mesh n) b ^ ⌊t / (2 * mesh n ^ 2)⌋₊) v)
      atTop (𝓝 (rotor b t v)) :=
  dysonOp_strong mesh_limit mesh_pos
    (Eventually.of_forall fun n => positivePair_norm (mesh n) b)
    (Eventually.of_forall fun n => positivePairDefect_norm (mesh n) b)
    (Eventually.of_forall fun n => positivePair_decompose (mesh n) b)
    (positivePairDefect_limit b) ht (floor_clock mesh_limit mesh_pos ht) v

private theorem real_nn {a : ℝ} (ha : 0 ≤ a) : (0:ℂ) ≤ a :=
  Complex.nonneg_iff.mpr ⟨ha, rfl⟩

private theorem latitude_nonneg {v : Modes} (hv : ∀ j, 0 ≤ v j) (i : ℕ) :
    0 ≤ latitude v i := by
  change 0 ≤ lower v i + raise v i
  refine add_nonneg (mul_nonneg (real_nn (coeff_nonneg _)) (hv _)) ?_
  by_cases hi : ∃ j, up j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [raise_up]
    exact mul_nonneg (real_nn (coeff_nonneg _)) (hv _)
  · rw [raise_edge _ _ hi]

private theorem positivePair_bound {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) (b : ℝ)
    {v : Modes} (hv : ∀ i, 0 ≤ v i) (i : ℕ) :
    ((Real.exp (-(2*δ^2 * (b^2/16))) * p i.sqrt δ ^ 2 : ℝ) : ℂ) * v i ≤
      positivePair δ b v i := by
  let u := 2 * δ^2 * (b^2/16)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : Real.exp (-u) ≤ (1+u)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity), add_comm]
    exact Real.add_one_le_exp _
  let w := (step δ^2) v
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    unfold w
    rw [step_pow_apply _ hδ hd]
    exact mul_nonneg (real_nn (sq_nonneg _)) (hv j)
  have hz : 0 ≤ latitude (latitude w) i := latitude_nonneg (latitude_nonneg hw) _
  rw [Complex.ofReal_mul, mul_assoc, ← step_pow_apply _ hδ hd]
  change (Real.exp (-u) : ℂ) * w i ≤
    (1+u)⁻¹ • (w i + u • latitude (latitude w) i)
  rw [Complex.real_smul, Complex.real_smul]
  exact mul_le_mul (Complex.le_def.mpr ⟨he, rfl⟩)
    (le_add_of_nonneg_right (mul_nonneg (real_nn hu) hz)) (hw i) (real_nn (by positivity))

private theorem positivePair_pow_bound {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
    (b : ℝ) (k : ℕ) {v : Modes} (hv : ∀ j, 0 ≤ v j) (i : ℕ) :
    (((Real.exp (-(2*δ^2 * (b^2/16))) * p i.sqrt δ ^ 2) ^ k : ℝ) : ℂ) * v i ≤
      (positivePair δ b ^ k) v i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have h₀ (j : ℕ) : 0 ≤ (positivePair δ b ^ k) v j :=
      le_trans (mul_nonneg (real_nn (by positivity)) (hv j)) (ih j)
    rw [pow_succ' (_ : ℝ), Complex.ofReal_mul, mul_assoc, pow_succ' (positivePair _ _),
      mul_apply_eq_comp]
    exact (mul_le_mul_of_nonneg_left (ih i) (real_nn (by positivity))).trans
      (positivePair_bound hδ hd b h₀ i)

/-- Harmonic-coordinate lower bound. For inputs with real nonnegative
coordinates the output coordinates are also real and nonnegative. -/
theorem rotor_lower (b : ℝ) {t : ℝ} (ht : 0 < t) {v : Modes} (hv : ∀ j, 0 ≤ v j)
    (i : ℕ) :
    ((Real.exp (-t * (b^2/16)) * freeHeat t i.sqrt : ℝ) : ℂ) * v i ≤ rotor b t v i := by
  let r := fun n => ⌊t / (2 * mesh n ^ 2)⌋₊
  have clock : Tendsto (fun n => (r n : ℝ) * (2 * mesh n ^ 2)) atTop (𝓝 t) :=
    floor_clock mesh_limit mesh_pos ht.le
  have hp := free_mode_limit (r := r) ht mesh_limit
    (clock.congr' (Eventually.of_forall fun n => by ring)) i.sqrt
  have hE := (Real.continuous_exp.tendsto _).comp (clock.neg.mul_const (b^2/16))
  have hl := ((Complex.continuous_ofReal.tendsto _).comp (hE.mul hp)).mul_const (v i)
  have hr := tendsto_const_nhds.inner (𝕜 := ℂ) (x := basis i) (positivePair_limit b ht.le v)
  simp only [basis_inner] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [mesh_pos, mesh_limit.eventually_le_const (by positivity : 0 < Real.pi/4)]
    with n hn hd
  have hb := positivePair_pow_bound hn hd b (r n) hv i
  rw [mul_pow, ← Real.exp_natCast_mul,
    show (r n : ℝ) * -(2 * mesh n ^ 2 * (b^2/16)) =
      -((r n : ℝ) * (2 * mesh n ^ 2)) * (b^2/16) by ring, ← pow_mul] at hb
  exact hb

private theorem basis_nonneg (i j : ℕ) : 0 ≤ basis i j := by
  by_cases h : j = i
  · subst j
    simp [basis]
  · rw [basis, lp.single_apply_ne _ _ _ h]

private theorem rotor_form_term_lower (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (i : ℕ) :
    ((Real.exp (-s * (a^2/16) + -t * (b^2/16)) * freeHeat (s+t) i.sqrt : ℝ) : ℂ) ≤
      ⟪basis i, rotor a s (rotor b t (basis i))⟫_ℂ := by
  have hv (j : ℕ) : 0 ≤ rotor b t (basis i) j :=
    le_trans (mul_nonneg (real_nn (mul_nonneg (Real.exp_pos _).le (freeHeat_pos _ _).le))
      (basis_nonneg i j)) (rotor_lower b ht (basis_nonneg i) j)
  rw [basis_inner, Real.exp_add, freeHeat_add, mul_mul_mul_comm, Complex.ofReal_mul]
  have hh := rotor_lower b ht (basis_nonneg i) i
  rw [show basis i i = 1 by simp [basis], mul_one] at hh
  exact (mul_le_mul_of_nonneg_left hh
    (real_nn (mul_nonneg (Real.exp_pos _).le (freeHeat_pos _ _).le))).trans
      (rotor_lower a hs hv i)

/-- A real lower bound for the trace of two rotor factors with arbitrary
fields and positive times. -/
theorem rotor_form_lower (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (Real.exp (-s * (a^2/16) + -t * (b^2/16)) : ℂ) * form (heatOp s) (heatOp t) ≤
      form (rotor a s) (rotor b t) := by
  have hf := hasSum_degrees (fun l => (freeHeat_pos (s+t) l).le)
    (free_heat_summable (add_pos hs ht))
  rw [form_heatOp hs ht, ← hf.tsum_eq, Complex.ofReal_tsum,
    ← (Complex.summable_ofReal.mpr hf.summable).tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_)
    ((Complex.summable_ofReal.mpr hf.summable).mul_left _) (rotor_trace_summable a b hs ht)
  rw [← Complex.ofReal_mul]
  exact rotor_form_term_lower a b hs ht i

/-- The Feynman–Kac lower bound of §S38. In particular, the midpoint
trace is real at every field, including zero. -/
theorem feynman_kac_lower {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    (heatTrace calculus rotor x ξ h).im = 0 ∧
    (heatTrace calculus rotor x ξ 0).re * Real.exp (-h^2 * ξ^2/(64*x*(1-x))) ≤
      (heatTrace calculus rotor x ξ h).re := by
  have hy' := sub_pos.mpr hy
  have hs : 0 < ξ^2 * x := by positivity
  have ht : 0 < ξ^2 * (1-x) := by positivity
  have hb := rotor_form_lower (h/(2*x)) (-h/(2*(1-x))) hs ht
  have he : -(ξ^2*x) * ((h/(2*x))^2/16) + -(ξ^2*(1-x)) * ((-h/(2*(1-x)))^2/16) =
      -h^2 * ξ^2/(64*x*(1-x)) := by
    field_simp
    ring
  rw [he, form_heatOp hs ht, show ξ^2*x + ξ^2*(1-x) = ξ^2 by ring,
    ← Complex.ofReal_mul, Complex.le_def, Complex.ofReal_im, Complex.ofReal_re] at hb
  rw [(normalization hx hy hξ).1, Complex.ofReal_re, mul_comm]
  exact ⟨hb.2.symm, hb.1⟩

/-- The lower bound is strictly positive at finite field and interior marks. -/
theorem heatTrace_pos {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    0 < heatTrace calculus rotor x ξ h := by
  have hb := feynman_kac_lower hx hy hξ h
  exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le
    (normalization hx hy hξ).2) (Real.exp_pos _)) hb.2, hb.1.symm⟩

end Pendulum.Spherical
