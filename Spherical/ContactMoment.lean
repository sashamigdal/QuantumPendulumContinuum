module

public import Spherical.DisplacementTrace
public import Spherical.Contact
public import Spherical.ContactAxis

/-!
# Mean square distance from the physical mean

First bound distances to the initial point in physical units.
The distance of the initial point to the mean is controlled by
the average of these squares. Every other centered midpoint
then has the same order of growth.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.ContactMoment
open MeasureTheory DisplacementTrace
open scoped RealInnerProductSpace

def distSq {N : ℕ} (β : ℝ) (k : ℕ) (X : Polygon N) :=
  ‖(markEdge β X k).start - (markEdge β X 0).start‖^2

def meanSq {N : ℕ} (β : ℝ) (X : Polygon N) :=
  ‖polygonMean β X - (markEdge β X 0).start‖^2

@[fun_prop] theorem distSq_cont {N : ℕ} (β : ℝ) (k : ℕ) :
    Continuous (distSq (N := N) β k) := by unfold distSq markEdge; fun_prop

@[fun_prop] theorem meanSq_cont {N : ℕ} (β : ℝ) :
    Continuous (meanSq (N := N) β) := by unfold meanSq markEdge; fun_prop

def radiusCost := 1+6*cost*(Real.pi/2)^2

theorem radiusCost_one : 1 ≤ radiusCost :=
  le_add_of_nonneg_right (by have := cost_pos; positivity)

theorem regular {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    ∀ᵐ X ∂closedPathProbability β hb N hs he, ∀ k, (markEdge β X k).regular :=
  Measure.smul_absolutelyContinuous.ae_le (markEdge_regular hb hs)

private theorem radius_scale {β : ℝ} (hb : 0 < β ∧ β < Real.pi) :
    (|polygonRadius β| * β)^2 ≤ (Real.pi/2)^2 := by
  have hβ := hb.1
  have h := Real.mul_le_sin (show 0 ≤ β/2 by linarith) (show β/2 ≤ Real.pi/2 by linarith [hb.2])
  have hs : 0 < Real.sin (β/2) := lt_of_lt_of_le (by positivity) h
  apply pow_le_pow_left₀ (by positivity)
  rw [polygonRadius,abs_of_pos (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ Real.pi_pos).mp (show β/Real.pi ≤ Real.sin (β/2) by
    convert h using 1; ring)]

theorem dist_bound {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hN : 64 ≤ N)
    (hn : m < N) :
    (∫ X, distSq β m X ∂closedPathProbability β hb N hs he) ≤ radiusCost * N := by
  let μ := closedPathProbability β hb N hs he
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hc := cost_pos
  by_cases hm : 2 ≤ m
  · let d (i : Fin 3) (X : Polygon N) :=
      ⟪axis i,(cyclePolygon N X m).val - (cyclePolygon N X 0).val⟫^2
    have hi (i : Fin 3) : Integrable (d i) μ :=
      Continuous.integrable_of_hasCompactSupport (by unfold d; fun_prop) (.of_compactSpace _)
    have hd (X : Polygon N) : distSq β m X = |polygonRadius β|^2 * ∑ i, d i X := by
      simp only [distSq,markEdge,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,d,
        EuclideanSpace.norm_sq_eq,axis_inner,sq_abs]
    simp_rw [hd]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    have hbnd (i : Fin 3) : (∫ X, d i X ∂μ) ≤ 2*cost*(β^2*N) :=
      displacement_bound hb hu hs he hN hm hn ⟨axis i,by simp⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hbnd i))
      (sq_nonneg _)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    unfold radiusCost
    linarith only [mul_le_mul_of_nonneg_left (radius_scale hb)
      (by positivity : 0 ≤ 6*cost*N),hp]
  · have h : ∀ᵐ X ∂μ, distSq β m X ≤ 1 := by
      filter_upwards [regular hb hs he] with X hX
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp [distSq]
      · change ‖(markEdge β X 0).jump‖^2 ≤ 1
        rw [(hX 0).1,one_pow]
    have hi : Integrable (distSq β m) μ := (distSq_cont _ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
    refine (integral_mono_ae hi (integrable_const _) h).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    exact one_le_mul_of_one_le_of_one_le radiusCost_one hp

private theorem mean_ineq {N : ℕ} (hp : 0 < N) (β : ℝ) (X : Polygon N) :
    meanSq β X ≤ (N:ℝ)⁻¹ * ∑ i : Fin N, distSq β i X := by
  let a := (markEdge β X 0).start
  let u := polygonMean β X - a
  let v (i : Fin N) := (markEdge β X i).start - a
  have hu : ∑ i, v i = (N:ℝ) • u := by
    have h (i : Fin N) : (markEdge β X i).start = polygonRadius β • (X i).val := by
      simp [markEdge,cyclePolygon,Nat.mod_eq_of_lt i.isLt,i.isLt]
    simp only [v,h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      u,polygonMean,smul_sub,smul_inv_smul₀ (by positivity : (N:ℝ) ≠ 0),Nat.cast_smul_eq_nsmul]
  have ht (i : Fin N) : 2 * ⟪u,v i⟫ - ‖u‖^2 ≤ ‖v i‖^2 := by
    linarith only [norm_sub_sq_real u (v i),sq_nonneg ‖u-v i‖]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← inner_sum,hu,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change ‖u‖^2 ≤ (N:ℝ)⁻¹ * ∑ i, ‖v i‖^2
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith only [hs]

theorem mean_bound {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hN : 64 ≤ N) :
    (∫ X, meanSq β X ∂closedPathProbability β hb N hs he) ≤ radiusCost * N := by
  let μ := closedPathProbability β hb N hs he
  have hi (i : Fin N) : Integrable (distSq β i) μ :=
    (distSq_cont _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : 0 < N := by omega
  refine (integral_mono ((meanSq_cont _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) (mean_ineq hp β)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun (i : Fin N) _ => dist_bound hb hu hs he hN i.isLt)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

end Pendulum.Spherical.ContactMoment
