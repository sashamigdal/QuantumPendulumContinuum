module

public import Spherical.Axis
public import Spherical.PhaseFunction

/-!
# A uniform distance between a phased constant and the constants

For any field strength with |b| ≥ a > 0, take two unit directions whose
difference is r/b times the north pole, where r = min a (π/2). The
quotient of their two phases has the fixed frequency r. Rotation invariance
and the triangle inequality then give a positive lower bound independent
of b. This replaces the explicit integral of the phase by a geometric
argument and also covers unbounded fields.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

private def tilted (t : ℝ) (ht : |t| ≤ 1) : Point :=
  ⟨t • north.val + Real.sqrt (1-t^2) • tangent 1, by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h : 0 ≤ 1-t^2 := by
      rw [← sq_abs]
      exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) ht)
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, north_tangent,
      norm_smul, norm_smul, point_norm, tangent_norm, norm_one, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h]
    ring⟩

private theorem directions {r b : ℝ} (hr : 0 < r) (hb : r ≤ |b|) :
    ∃ e f : Point, ∀ x : Point,
      b * ⟪e.val, x.val⟫ = r * height x + b * ⟪f.val, x.val⟫ := by
  have hb' := hr.trans_le hb
  let t := r / (2*b)
  have ht : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨tilted t ht, tilted (-t) (by rwa [abs_neg]), fun x => ?_⟩
  have he : b * t = r/2 := by
    have h := abs_pos.mp hb'
    dsimp [t]
    field_simp
  have hn : ⟪north.val, x.val⟫ = height x := axis_inner 0 _
  simp only [tilted, inner_add_left, real_inner_smul_left, neg_sq, hn]
  linear_combination 2 * height x * he

private def directedPhase (b : ℝ) (e : Point) : C(Point,ℂ) :=
  ⟨fun x => phaseFun (2*b) (act (frame e) x), (phaseFun _).continuous.comp (act_right _)⟩

private theorem phase_eval (b : ℝ) (x : Point) :
    phaseFun (2*b) x = Complex.exp ((↑(b * height x) : ℂ) * Complex.I) := by
  rw [phaseFun_apply, scale, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

private theorem directed_eval (b : ℝ) (e x : Point) :
    directedPhase b e x = Complex.exp ((↑(b * ⟪e.val, x.val⟫) : ℂ) * Complex.I) := by
  unfold directedPhase
  simp only [ContinuousMap.coe_mk, phase_eval, height_frame]

private theorem directed_norm (b : ℝ) (e : Point) (z w : ℂ) :
    ‖includeC (z • directedPhase b e - w • (1 : C(Point,ℂ)))‖ =
      ‖includeC (z • phaseFun (2*b) - w • (1 : C(Point,ℂ)))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    includeC_inner, includeC_inner]
  conv_rhs => rw [← uniform_act (frame e) _ (by fun_prop)]
  rfl

private theorem norm_directed_mul (b : ℝ) (e : Point) (F : C(Point,ℂ)) :
    ‖includeC (F * directedPhase b e)‖ = ‖includeC F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    includeC_inner, includeC_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have h : directedPhase b e x * conj (directedPhase b e x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, directed_eval, Complex.norm_exp_ofReal_mul_I,
      one_pow, Complex.ofReal_one]
  rw [mul_apply, map_mul]
  linear_combination conj (F x) * F x * h

private theorem phase_distance {r b : ℝ} (hr : 0 < r) (hb : r ≤ |b|) (z w : ℂ) :
    ‖z‖ * ‖includeC (phaseFun (2*r) - 1)‖ ≤
      2 * ‖includeC (z • phaseFun (2*b) - w • (1 : C(Point,ℂ)))‖ := by
  obtain ⟨e,f,hef⟩ := directions hr hb
  have he : (phaseFun (2*r) - 1) * directedPhase b f =
      directedPhase b e - directedPhase b f := by
    rw [sub_mul, one_mul]
    congr 1
    ext x
    rw [mul_apply, phase_eval, directed_eval, directed_eval, hef,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (includeC (z • directedPhase b e))
    (includeC (w • (1 : C(Point,ℂ))))
    (includeC (z • directedPhase b f))
  rw [norm_sub_rev (includeC (w • (1 : C(Point,ℂ)))), ← map_sub, ← map_sub,
    ← map_sub, directed_norm, directed_norm,
    ← smul_sub z (directedPhase b e) (directedPhase b f), ← he, map_smul,
    norm_smul, norm_directed_mul, ← two_mul] at ht
  exact ht

private theorem phase_distance_pos {r : ℝ} (hr : 0 < r) (hu : r < Real.pi) :
    0 < ‖includeC (phaseFun (2*r) - 1)‖ := by
  apply norm_pos_iff.mpr
  intro he
  have e : phaseFun (2*r) = 1 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) uniform
    rw [map_sub, sub_eq_zero] at he
    exact he
  have h := congrArg Complex.im (DFunLike.congr_fun e north)
  have hn : height north = 1 := by simp [height, north, axis, EuclideanSpace.single]
  rw [phase_eval, hn, mul_one, Complex.exp_ofReal_mul_I_im, one_apply,
    Complex.one_im] at h
  exact (Real.sin_pos_of_pos_of_lt_pi hr hu).ne h.symm

/-- The nonconstant part of a phased constant controls its original size,
even when one subtracts an arbitrary constant. -/
theorem phase_separation {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {b : ℝ}, a ≤ |b| → ∀ z w : ℂ,
      d * ‖z‖ ≤ ‖z • phase (2*b) (basis 0) - w • basis 0‖ := by
  let r := min a (Real.pi/2)
  have hr : 0 < r := by unfold r; positivity
  have hu : r < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let c := ‖includeC (phaseFun (2*r) - 1)‖
  have hc : 0 < c := phase_distance_pos hr hu
  refine ⟨min (c/2) 1, by positivity, min_le_right _ _, fun {b} hb z w => ?_⟩
  have hm : mode 0 = 1 := by
    ext x
    simpa [rawNorm, raw, Polynomial.coeff_one] using mode_index 0 0 (by omega) x
  rw [← fourier_mode 0, ← fourier_phase, hm, mul_one, ← map_smul fourier, ← map_smul fourier, ← map_sub,
    LinearIsometryEquiv.norm_map, ← map_smul, ← map_smul, ← map_sub]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ?_
  unfold c
  linarith [phase_distance hr ((min_le_left _ _).trans hb) z w]

end Pendulum.Spherical
