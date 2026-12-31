module

public import Spherical.PairReduction
public import Spherical.AllMarks

/-!
# Finite mesh errors at the antipodal end

The uncentered curl product costs two powers of the angular defect.
Within four sites of either endpoint this estimate alone suffices, since
the short-arc majorant there grows at least as fast as √N/2.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

theorem loop_mass_one {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (he : Even N) : 1 ≤ (closedPathMeasure β hb N hs).real Set.univ := by
  simpa only [← closedPathMeasure_mass β hb N hs,Complex.ofReal_re] using
    closedWalk_ge_one β hb N hs he

theorem contact_geometry {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    |polygonRadius (Real.pi-δ)| ≤ 1 ∧ contactScale (Real.pi-δ) ≤ 2*δ := by
  have hc : 1/2 ≤ Real.cos (δ/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])
  have hp : 0 < Real.cos (δ/2) := by linarith
  have hh := Real.cos_le_one (δ/2)
  have he := Real.sin_sq_add_cos_sq (δ/2)
  have hs := Real.sin_le (show 0 ≤ δ/2 by linarith)
  have hs' := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ δ/2 by linarith)
    (by linarith [Real.two_le_pi])
  have ht : 1 - Real.cos (δ/2) ≤ Real.sin (δ/2) := by
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]
  let r := polygonRadius (Real.pi-δ)
  have hr : r * (2 * Real.cos (δ/2)) = 1 := by
    unfold r polygonRadius
    rw [sub_div, Real.sin_pi_div_two_sub,div_mul_cancel₀ _ (by positivity)]
  have hr' : 0 ≤ r := by nlinarith
  have hr₁ : r ≤ 1 := by nlinarith
  have hr₂ : 1 ≤ 2*r := by nlinarith
  have h₁ : |1-2*r| ≤ δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht hr']
  have h₂ : Real.sqrt (r^2-1/4) ≤ δ/2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    calc
      r^2-1/4 = r^2*Real.sin (δ/2)^2 := by
        nlinarith only [congrArg (fun x : ℝ => x^2) hr,congrArg (fun x => r^2*x) he]
      _ ≤ 1^2*(δ/2)^2 := by gcongr
      _ = _ := by ring
  refine ⟨(abs_of_nonneg hr').le.trans hr₁,?_⟩
  change 2*Real.sqrt (r^2-1/4) + |1-2*r| ≤ _
  linarith

theorem curl_geometric {N m : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N) (h : ℝ) :
    (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (curlProduct m (Real.pi-δ))‖ ≤
      8*(N*δ^2)*(closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  let β := Real.pi-δ
  let μ := closedPathMeasure β hb N hs
  have hi : ‖weightedVertex m β h north hb hs (curlProduct m β)‖ ≤
      ∫ _ : Polygon N, 8*δ^2 ∂μ := by
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [markEdge_regular hb hs] with X hX
    have hm (k : ℕ) := (markEdge_bounds β X k (hX k)).1.trans (contact_geometry hd hu).2
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,vertexObservable,
      ContinuousMap.coe_mk,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one,
      curlProduct,MarkEdge.curl_dot,MarkEdge.centered]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)) (mul_le_mul (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity))).trans ?_
    rw [(hX 0).1,(hX m).1]
    nlinarith only [mul_le_mul (hm 0) (hm m) (norm_nonneg _) (by positivity)]
  rw [integral_const,smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg N)).trans_eq ?_
  unfold μ β
  ring

theorem end_mark {N m : ℕ} (hm : 0 < m) (hn : m < N) (he : m < 5 ∨ N < m+5) :
    Real.sqrt N ≤ 2 * markMajorant ((m:ℝ)/N) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq : (m:ℝ) < N := by exact_mod_cast hn
  have hx : 0 < min ((m:ℝ)/N) (1-m/N) :=
    lt_min (by positivity) (sub_pos.mpr ((div_lt_one hp).mpr hq))
  have ht : (N:ℝ) * min ((m:ℝ)/N) (1-m/N) ≤ 4 := by
    rw [mul_min_of_nonneg _ _ hp.le,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
    rcases he with he | he
    · exact (min_le_left _ _).trans (by exact_mod_cast (show m ≤ 4 by omega))
    · exact (min_le_right _ _).trans (sub_le_iff_le_add.mpr (by
        exact_mod_cast (show N ≤ 4+m by omega)))
  unfold markMajorant
  rw [mul_add,← mul_div_assoc,mul_one]
  refine le_add_of_nonneg_of_le (by norm_num) ?_
  rw [le_div_iff₀ (by positivity),← Real.sqrt_mul hp.le, Real.sqrt_le_iff]
  exact ⟨by norm_num,by norm_num; exact ht⟩

end Pendulum.Spherical
