module

public import Spherical.TraceCurvature
public import Spherical.Contact

/-!
# Uniform second moments on a compact interval of diffusion times

The characteristic function at 1/N probes the entire support of the
direction sum inside the interval where a quadratic lower bound for
1 − cos is valid. The finite trace estimate therefore controls the
second moment directly. The measure here is the unnormalized closed
polygon measure.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace

private theorem directionSum_bound {N : ℕ} (e : Point) (X : Polygon N) :
    |directionSum N e X| ≤ N := by
  unfold directionSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun (i : Fin N) _ => abs_real_inner_le_norm e.val (X i).val)).trans ?_)
  simp

private theorem vertexPhase_cos {N : ℕ} (e : Point) (X : Polygon N) (u : ℝ) :
    (vertexPhase N N u u e X).re = Real.cos (u * directionSum N e X) := by
  rw [vertexPhase, ContinuousMap.coe_mk, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  simp [directionSum, Finset.mul_sum]

private def phaseDifference (N : ℕ) (e : Point) (u : ℝ) : C(Polygon N,ℂ) :=
  (vertexPhase N N u u e - vertexPhase N N 0 0 e) -
  (vertexPhase N N 0 0 e - vertexPhase N N (-u) (-u) e)

private theorem phaseDifference_sq {N : ℕ} (e : Point) (X : Polygon N) {u : ℝ}
    (hu : 0 ≤ u) (hv : u*N ≤ 1) :
    u^2 * (directionSum N e X)^2 ≤ -4 * (phaseDifference N e u X).re := by
  have hz : |u * directionSum N e X| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg hu]
    exact (mul_le_mul_of_nonneg_left (directionSum_bound e X) hu).trans
      (hv.trans (by linarith [Real.two_le_pi]))
  have hp : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]
  simp only [phaseDifference, sub_apply, Complex.sub_re, vertexPhase_cos, zero_mul,
    Real.cos_zero, neg_mul, Real.cos_neg]
  linarith [Real.cos_le_one_sub_mul_cos_sq hz,
    mul_le_mul_of_nonneg_right hp (sq_nonneg (u * directionSum N e X))]

private theorem vertexPhase_joint {N : ℕ} {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hu : δ ≤ Real.pi/4) (e : Point) (u : ℝ) :
    jointIntegral (Real.pi-δ) (source_angle hd) N hs (vertexPhase N N u u e) =
      diagonalTrace (pair δ u ^ (N/2)) := by
  rw [← closedPathMeasure_integral, vertexPhase_trace _ _ _ _ _ _ hd he hs le_rfl]
  simp [vertexTrace, vertexJoin, Nat.even_iff.mp he, vertexPair, vertexForward,
    fullStep_eq_step _ ⟨hd.1,hu⟩, phase_zero_field, pair]

/-- An unnormalized moment bound uniform down to zero diffusion time. -/
theorem directionSum_sq_global :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ : ℝ} (hs : 6 ≤ N) (hd : 0 < δ ∧ δ < Real.pi),
      32 ≤ N → Even N → δ ≤ Real.pi/4 → ∀ e : Point,
      (∫ X, (directionSum N e X)^2 ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs) ≤
        C*(1+N*δ^2)^2 := by
  obtain ⟨K,hK,h⟩ := pair_trace_global
  refine ⟨4*K,by positivity,?_⟩
  intro N δ hs hd hN he hu e
  let C := K*(1+N*δ^2)^2
  let μ := closedPathMeasure (Real.pi-δ) (source_angle hd) N hs
  let u := (N:ℝ)⁻¹
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hv : 0 < u := by unfold u; positivity
  have hv' : |u| ≤ 1 := by rw [abs_of_pos hv]; exact inv_le_one_of_one_le₀ hn
  have hw : u*N ≤ 1 := (inv_mul_cancel₀ hp.ne').le
  have hb : ‖jointIntegral (Real.pi-δ) (source_angle hd) N hs (phaseDifference N e u)‖ ≤
      C*u^2 := by
    simp only [phaseDifference, map_sub, vertexPhase_joint hd he hs hu]
    exact h hN hd.1 hu hv'
  have hi : Integrable (⇑(phaseDifference N e u)) μ :=
    (phaseDifference N e u).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun X => (directionSum N e X)^2) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold directionSum; fun_prop) (.of_compactSpace _)
  have hineq := integral_mono (hj.const_mul (u^2)) (hi.re.const_mul (-4))
    (fun X => phaseDifference_sq e X hv.le hw)
  rw [integral_const_mul, integral_const_mul,
    integral_re hi] at hineq
  have hr : -(∫ X, phaseDifference N e u X ∂μ).re ≤ C*u^2 := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    unfold μ
    rw [closedPathMeasure_integral]
    exact hb
  change u^2 * (∫ X, (directionSum N e X)^2 ∂μ) ≤ -4 * (∫ X, phaseDifference N e u X ∂μ).re
    at hineq
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  change u^2 * (∫ X, (directionSum N e X)^2 ∂μ) ≤ _
  unfold C at hr
  linarith

/-- The sum of the directions has a uniformly bounded second moment
along every axis. There is no independence requirement on the steps. -/
theorem directionSum_sq_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ : ℝ} (hs : 6 ≤ N) (hd : 0 < δ ∧ δ < Real.pi),
      32 ≤ N → Even N → δ ≤ Real.pi/4 → a ≤ N*δ^2 → N*δ^2 ≤ t → ∀ e : Point,
      (∫ X, (directionSum N e X)^2 ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs) ≤ C := by
  obtain ⟨K,hK,h⟩ := directionSum_sq_global
  refine ⟨K*(1+t)^2,by positivity,?_⟩
  intro N δ hs hd hN he hu hl hT e
  have := ha.trans_le hl
  exact (h hs hd hN he hu e).trans (by gcongr)

private def coordPoint (i : Fin 3) : Point := ⟨axis i, by simp⟩

private theorem polygonMean_norm_sq {N : ℕ} (β : ℝ) (X : Polygon N) :
    ‖polygonMean β X‖^2 = (polygonRadius β)^2 / (N:ℝ)^2 *
      ∑ i : Fin 3, (directionSum N (coordPoint i) X)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, ← axis_inner]
  change ⟪(coordPoint i).val, polygonMean β X⟫^2 = _
  rw [polygonMean_axis, axisMean, ← Finset.mul_sum, directionSum, div_pow, mul_pow]
  ring

private theorem radius_sq_le_one {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) :
    (polygonRadius (Real.pi-δ))^2 ≤ 1 := by
  have h : 1/2 ≤ Real.cos (δ/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [polygonRadius, sub_div, Real.sin_pi_div_two_sub, one_div]
  exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))

/-- The estimate holds for every positive diffusion time, with explicit growth. -/
theorem polygonMean_sq_global :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ : ℝ} (hs : 6 ≤ N) (hd : 0 < δ ∧ δ < Real.pi),
      32 ≤ N → Even N → δ ≤ Real.pi/4 →
      (∫ X, ‖polygonMean (Real.pi-δ) X‖^2 ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs)
        ≤ C*(1+N*δ^2)^2/(N:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := directionSum_sq_global
  refine ⟨3*C,by positivity,?_⟩
  intro N δ hs hd hN he hu
  simp_rw [polygonMean_norm_sq]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Continuous.integrable_of_hasCompactSupport
    (by unfold directionSum; fun_prop) (.of_compactSpace _))]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => h hs hd hN he hu (coordPoint i))) (by positivity)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, mul_assoc (3:ℝ) C]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (radius_sq_le_one hd.1 hu)) (sq_nonneg _)

/-- The unnormalized second moment of the physical polygon mean is
O(1/N²), uniformly on compact positive diffusion-time intervals. -/
theorem polygonMean_sq_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {δ : ℝ} (hs : 6 ≤ N) (hd : 0 < δ ∧ δ < Real.pi),
      32 ≤ N → Even N → δ ≤ Real.pi/4 → a ≤ N*δ^2 → N*δ^2 ≤ t →
      (∫ X, ‖polygonMean (Real.pi-δ) X‖^2 ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs)
        ≤ C/(N:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := polygonMean_sq_global
  refine ⟨C*(1+t)^2,by positivity,?_⟩
  intro N δ hs hd hN he hu hl hT
  have := ha.trans_le hl
  exact (h hs hd hN he hu).trans (by gcongr)

end Pendulum.Spherical
