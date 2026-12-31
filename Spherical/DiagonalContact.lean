module

public import Spherical.Contact
public import Spherical.PathProbability

/-!
# The coincident term in the probability average

The two curls refer to the same outgoing edge and the phase uses its
centered midpoint. The quantity below includes the prefactor 1/N.
It is subtracted from the sum over distinct marks. The estimate is
uniform above any fixed positive lower angle and uses no cancellation
in the phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Matrix

def diagonalIntegrand {N : ℕ} (β h : ℝ) (e : Point) (X : Polygon N) : ℂ :=
  let u := markEdge β X 0
  let A := polygonMean β X
  ((u.curl A ⬝ᵥ u.curl A : ℝ) : ℂ) *
    Complex.exp (Complex.I * ↑(h * N * ⟪e.val,u.centered A⟫))

@[fun_prop] theorem diagonalIntegrand_continuous (N : ℕ) (β h : ℝ) (e : Point) :
    Continuous (fun X : Polygon N => diagonalIntegrand β h e X) := by
  simp only [diagonalIntegrand, MarkEdge.curl_dot, MarkEdge.centered, MarkEdge.mid,
    MarkEdge.jump, markEdge]
  fun_prop

def diagonalContact (N : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) : ℂ :=
  (N:ℂ)⁻¹ * ∫ X, diagonalIntegrand β h e X ∂closedPathProbability β hb N hs he

private theorem mean_radius {N : ℕ} (hn : 0 < N) (β : ℝ) (X : Polygon N) :
    ‖polygonMean β X‖ ≤ |polygonRadius β| := by
  rw [polygonMean, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul]

private theorem mid_radius {N : ℕ} (β : ℝ) (X : Polygon N) :
    ‖(markEdge β X 0).mid‖ ≤ |polygonRadius β| := by
  rw [MarkEdge.mid, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  simp only [markEdge, norm_smul, point_norm, Real.norm_eq_abs,mul_one]
  linarith

private theorem diagonal_bound {N : ℕ} (hn : 0 < N) (β h : ℝ) (e : Point) (X : Polygon N)
    (hr : (markEdge β X 0).regular) :
    ‖diagonalIntegrand β h e X‖ ≤ 4 * polygonRadius β ^ 2 := by
  let u := markEdge β X 0
  let A := polygonMean β X
  have hc : ‖u.centered A‖ ≤ 2 * |polygonRadius β| := by
    rw [MarkEdge.centered,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (mid_radius β X) (mean_radius hn β X))
  have hu : ‖u.jump‖ = 1 := hr.1
  have hB : |u.curl A ⬝ᵥ u.curl A| ≤ ‖u.centered A‖ ^ 2 := by
    rw [MarkEdge.curl_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,
      real_inner_comm u.jump (u.centered A),abs_le]
    have h₁ := abs_real_inner_le_norm u.jump (u.centered A)
    rw [hu,one_mul] at h₁
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    constructor <;> nlinarith [sq_nonneg ⟪u.jump,u.centered A⟫]
  simp only [diagonalIntegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one]
  exact hB.trans ((pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by rw [mul_pow,sq_abs]; ring))

theorem diagonalContact_bound (N : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    ‖diagonalContact N β h e hb hs he‖ ≤ 4 * polygonRadius β ^ 2 / N := by
  rw [diagonalContact,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : ∀ᵐ X ∂closedPathProbability β hb N hs he, ∀ k, (markEdge β X k).regular :=
    Measure.smul_absolutelyContinuous.ae_le (markEdge_regular hb hs)
  have h₁ := norm_integral_le_of_norm_le (integrable_const (μ := closedPathProbability β hb N hs he)
    (4 * polygonRadius β ^ 2)) (hr.mono fun X hX => diagonal_bound (by omega) β h e X (hX 0))
  simpa using h₁

theorem diagonalContact_uniform {β₀ β : ℝ} (hl : 0 < β₀) (hβ : β₀ ≤ β)
    (N : ℕ) (h : ℝ) (e : Point) (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    ‖diagonalContact N β h e hb hs he‖ ≤ 4 * polygonRadius β₀ ^ 2 / N := by
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (half_pos hl) (show β₀/2 < Real.pi by linarith [hb.2])
  have h₂ : Real.sin (β₀/2) ≤ Real.sin (β/2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [hb.2])
      (by linarith)
  have h₃ := h₁.trans_le h₂
  refine (diagonalContact_bound N β h e hb hs he).trans ?_
  unfold polygonRadius
  gcongr

theorem diagonalContact_limit {N : ℕ → ℕ} {β : ℕ → ℝ}
    (h : ℕ → ℝ) (e : ℕ → Point) (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (hs : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n))
    (hN : Tendsto N atTop atTop) (hβ : Tendsto β atTop (𝓝 Real.pi)) :
    Tendsto (fun n => diagonalContact (N n) (β n) (h n) (e n) (hb n) (hs n) (he n))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (hn.const_div_atTop (4 * polygonRadius (Real.pi/2)^2)))
  filter_upwards [hβ.eventually_const_le (by linarith [Real.pi_pos] : Real.pi/2 < Real.pi)] with n hh
  exact diagonalContact_uniform (by positivity) hh _ _ _ (hb n) (hs n) (he n)

end Pendulum.Spherical
