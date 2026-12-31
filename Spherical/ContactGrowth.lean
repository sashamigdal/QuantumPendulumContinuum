module

public import Spherical.ContactMoment
public import Spherical.ContactWindow

/-!
# Growth of the absolute contact integral at small angles

The physical jump has unit length. Both curls and the two oriented
contacts can therefore be bounded by squared distances from the
physical mean. This gives linear growth per pair after integration,
even when the radius is arbitrarily large.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ContactMoment

private theorem cross_bound (a b c d : Space) :
    |(a.ofLp ⨯₃ b.ofLp) ⬝ᵥ (c.ofLp ⨯₃ d.ofLp)| ≤ 2*‖a‖*‖b‖*‖c‖*‖d‖ := by
  have dot (v w : Space) : v.ofLp ⬝ᵥ w.ofLp = ⟪v,w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rw [cross_dot_cross,dot,dot,dot,dot]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (abs_real_inner_le_norm a c) (abs_real_inner_le_norm b d)
    (abs_nonneg _) (by positivity)) (mul_le_mul (abs_real_inner_le_norm a d)
    (abs_real_inner_le_norm b c) (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem curl_bound {u v : MarkEdge} (hu : u.regular) (hv : v.regular) (A : Space) :
    |u.curl A ⬝ᵥ v.curl A| ≤ ‖u.centered A‖^2 + ‖v.centered A‖^2 := by
  refine (cross_bound (u.centered A) u.jump (v.centered A) v.jump).trans ?_
  rw [hu.1,hv.1]
  linarith only [sq_nonneg (‖u.centered A‖-‖v.centered A‖)]

private theorem oriented_bound {u v : MarkEdge} (hu : u.regular) (hv : v.regular) (A : Space)
    {N : ℕ} (hn : 0 < N) {κ : ℝ} (hκ : |κ| ≤ 1) :
    |u.contact v A N κ| ≤ 1 + ‖u.centered A‖^2 + 2*‖v.centered A‖^2 := by
  have he : (κ - 1/(2*(N:ℝ))) • u.jump - (N:ℝ)⁻¹ • (u.start-A) =
      κ • u.jump - (N:ℝ)⁻¹ • u.centered A := by
    simp only [MarkEdge.centered,MarkEdge.mid,MarkEdge.jump,div_eq_mul_inv,mul_inv_rev]
    module
  rw [MarkEdge.contact,he,abs_neg]
  let z := κ • u.jump - (N:ℝ)⁻¹ • u.centered A
  have hz : ‖z‖ ≤ 1 + ‖u.centered A‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,hu.1,mul_one,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    exact add_le_add hκ (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hn)))
  refine (cross_bound v.jump z (v.centered A) v.jump).trans ?_
  rw [hv.1]
  linarith only [mul_le_mul_of_nonneg_right hz (norm_nonneg (v.centered A)),
    sq_nonneg (1-‖v.centered A‖),sq_nonneg (‖u.centered A‖-‖v.centered A‖)]

private theorem center_bound {u : MarkEdge} (hu : u.regular) (A a : Space) :
    ‖u.centered A‖^2 ≤ 3*(1 + ‖u.start-a‖^2 + ‖A-a‖^2) := by
  have he : u.centered A = (1/2:ℝ) • u.jump + (u.start-a) - (A-a) := by
    unfold MarkEdge.centered MarkEdge.mid MarkEdge.jump
    module
  have hb : ‖u.centered A‖ ≤ 1 + ‖u.start-a‖ + ‖A-a‖ := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
    rw [norm_smul,hu.1]
    norm_num
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  linarith only [sq_nonneg (1-‖u.start-a‖),sq_nonneg (1-‖A-a‖),
    sq_nonneg (‖u.start-a‖-‖A-a‖)]

def major {N : ℕ} (β : ℝ) (m : ℕ) (X : Polygon N) := 16*(1 + distSq β m X + meanSq β X)

@[fun_prop] theorem major_cont {N : ℕ} (β : ℝ) (m : ℕ) :
    Continuous (major (N := N) β m) := by unfold major; fun_prop

theorem major_nonneg {N : ℕ} (β : ℝ) (m : ℕ) (X : Polygon N) : 0 ≤ major β m X := by
  unfold major distSq meanSq
  positivity

theorem pair_major {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N)
    (hm : m < N) (h : ℝ) (e : Point) :
    ∀ᵐ X ∂closedPathProbability β hb N hs he,
      ‖(pairWeight m β X:ℂ) * vertexObservable N m β h e X‖ ≤ major β m X := by
  have hn : 0 < N := by omega
  let κ := 1/2 - (m:ℝ)/N
  have hκ : |κ| ≤ 1 := by
    have hm' := (div_le_one (by positivity : 0 < (N:ℝ))).mpr (Nat.cast_le.mpr hm.le)
    rw [abs_le]
    unfold κ
    constructor <;> linarith [show 0 ≤ (m:ℝ)/N by positivity]
  filter_upwards [regular hb hs he] with X hX
  simp only [vertexObservable,ContinuousMap.coe_mk,norm_mul,Complex.norm_exp,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,
    Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
  let u := markEdge β X 0
  let v := markEdge β X m
  let A := polygonMean β X
  have hu : u.regular := hX 0
  have hv : v.regular := hX m
  have hc := center_bound hu A u.start
  rw [sub_self,norm_zero] at hc
  have hd := center_bound hv A u.start
  change |-(u.curl A ⬝ᵥ v.curl A) + (u.contact v A N κ + v.contact u A N (-κ))/2| ≤
    16*(1 + ‖v.start-u.start‖^2 + ‖A-u.start‖^2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [curl_bound hu hv A,abs_add_le (u.contact v A N κ) (v.contact u A N (-κ)),
    oriented_bound hu hv A hn hκ,oriented_bound hv hu A hn (by rwa [abs_neg] : |-κ| ≤ 1),
    hc,hd,sq_nonneg ‖v.start-u.start‖,sq_nonneg ‖A-u.start‖]

theorem diagonal_major {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N)
    (h : ℝ) (e : Point) :
    ∀ᵐ X ∂closedPathProbability β hb N hs he, ‖diagonalIntegrand β h e X‖ ≤ major β 0 X := by
  filter_upwards [regular hb hs he] with X hX
  simp only [diagonalIntegrand,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  let u := markEdge β X 0
  let A := polygonMean β X
  have hu : u.regular := hX 0
  refine (curl_bound hu hu A).trans ?_
  change _ ≤ 16*(1 + ‖u.start-u.start‖^2 + ‖A-u.start‖^2)
  linarith only [center_bound hu A u.start,sq_nonneg ‖u.start-u.start‖,sq_nonneg ‖A-u.start‖]

def growth := 16*(1+2*radiusCost)

theorem growth_pos : 0 < growth := by unfold growth; linarith only [radiusCost_one]

theorem major_bound {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hN : 64 ≤ N) (hn : m < N) :
    (∫ X, major β m X ∂closedPathProbability β hb N hs he) ≤ growth*N := by
  let μ := closedPathProbability β hb N hs he
  have hi : Integrable (distSq β m) μ :=
    (distSq_cont _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (meanSq β) μ :=
    (meanSq_cont _).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold major growth
  have hi' : Integrable (fun X => 1 + distSq β m X) μ := (integrable_const _).add hi
  rw [integral_const_mul,integral_add hi' hj,
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  linarith only [dist_bound hb hu hs he hN hn,mean_bound hb hu hs he hN,
    show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)]

end ContactMoment
open ContactMoment

theorem contact_linear_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ e : Point,
      ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4), ∀ h : ℝ,
        ‖contactWindow N 1 h e β‖ ≤ C * (N:ℝ)^2 := by
  refine ⟨2*growth,mul_pos two_pos growth_pos,?_⟩
  filter_upwards [eventually_ge_atTop 64] with N hn
  intro he e β hβ h
  have hb : 0 < β ∧ β < Real.pi := ⟨hβ.1,by linarith [hβ.2,Real.pi_pos]⟩
  have hs : 6 ≤ N := by omega
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hC := growth_pos
  have hm (k : ℕ) : Integrable (major β k) (closedPathProbability β hb N hs he) :=
    (major_cont _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [contactWindow_eq _ _ _ hb hs he,show 2*growth*(N:ℝ)^2 =
    growth*N^2 + growth*N^2 by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,Complex.norm_natCast,div_le_iff₀ hN]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (growth*N^2) ?_).trans ?_)
    · intro m hmem
      have hn' := (Finset.mem_Ico.mp hmem).2
      simp only [one_apply,one_mul,vorticityValues,norm_mul,Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
        (hm m) (pair_major hb hs he hn' h e)).trans (major_bound hb hβ.2.le hs he hn hn'))
        hN.le).trans_eq (by ring)
    · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
      gcongr
      exact Nat.sub_le _ _
  · rw [diagonalContact,norm_mul,norm_inv,Complex.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans ?_
    refine ((norm_integral_le_of_norm_le (hm 0) (diagonal_major hb hs he h e)).trans
      (major_bound hb hβ.2.le hs he hn (by omega))).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le

end Pendulum.Spherical
