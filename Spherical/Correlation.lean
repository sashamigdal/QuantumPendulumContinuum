module

public import Spherical.IntegratedEven
public import Spherical.Unordered
public import Spherical.PairSwap
public import Spherical.BulkSwap

/-!
# Conditional correlation from unordered pairs

The numerator is in rescaled units, with the common physical factor
1/(4τ²) removed. The orientation of each unordered pair is i < j.
The cyclic shift by N−i puts its first vertex at site zero. Only the
numerator has a coincident subtraction. Each angle is normalized by
the probability of closed walks before averaging over angles.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

def markedContact (N : ℕ) (β h : ℝ) (e : Point) (m : ℕ) : C(Polygon N,ℂ) :=
  ⟨fun X => (pairWeight m β X:ℂ) * vertexObservable N m β h e X, by fun_prop⟩

def unorderedSum {N : ℕ} (F : ℕ → C(Polygon N,ℂ)) (X : Polygon N) :=
  ∑ i ∈ range N, ∑ j ∈ Ico (i+1) N, F (j-i) (shiftPath N (N-i) X)

def coincidentSum {N : ℕ} (β h : ℝ) (e : Point) (X : Polygon N) :=
  ∑ i ∈ range N, diagonalIntegrand β h e (shiftPath N (N-i) X)

def closedAverage (N : ℕ) (β : ℝ) (F : Polygon N → ℂ) : ℂ :=
  if hb : 0 < β ∧ β < Real.pi then
    if hs : 6 ≤ N then
      if he : Even N then ∫ X, F X ∂closedPathProbability β hb N hs he else 0
    else 0
  else 0

def unorderedContact (N : ℕ) (h : ℝ) (e : Point) (β : ℝ) : ℂ :=
  closedAverage N β fun X => unorderedSum (markedContact N β h e) X -
    (2*(N:ℂ))⁻¹ * coincidentSum β h e X

def unorderedBulk (N : ℕ) (h : ℝ) (e : Point) (β : ℝ) : ℂ :=
  closedAverage N β (unorderedSum (fun m => midpointObservable N m β h e))

def correlationDenominator (N : ℕ) (l h : ℝ) (ρ : ℝ → ℝ) (e : Point) :=
  ∫ β in Set.Ioo l Real.pi, (ρ β:ℂ) * unorderedBulk N h e β

/-- The finite correlation C_N is a ratio of two averages. -/
def finiteCorrelation (N : ℕ) (l h : ℝ) (ρ : ℝ → ℝ) (e : Point) :=
  (∫ β in Set.Ioo l Real.pi, (ρ β:ℂ) * unorderedContact N h e β) /
    correlationDenominator N l h ρ e

private theorem closedAverage_eq {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (F : Polygon N → ℂ) :
    closedAverage N β F = ∫ X, F X ∂closedPathProbability β hb N hs he := by
  rw [closedAverage,dite_eq_left hb,dite_eq_left hs,dite_eq_left he]

theorem unorderedContact_eq {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (h : ℝ) (e : Point) :
    unorderedContact N h e β = (N:ℂ)/2 * contactWindow N 1 h e β := by
  let F := markedContact N β h e
  let G : C(Polygon N,ℂ) := ⟨diagonalIntegrand β h e,diagonalIntegrand_continuous _ _ _ _⟩
  let μ := closedPathProbability β hb N hs he
  have hi : Integrable (unorderedSum F) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold unorderedSum; fun_prop)
      (.of_compactSpace _)
  have hj : Integrable (coincidentSum β h e) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold coincidentSum; fun_prop)
      (.of_compactSpace _)
  have hf := unordered_average hb hs he F (fun _ hm hn => contact_swap hb hs he hm hn h e)
  have hg := diagonal_average hb hs he G
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [unorderedContact,closedAverage_eq hb hs he, integral_sub hi (hj.const_mul _),
    integral_const_mul,contactWindow_eq _ _ _ hb hs he]
  change (∫ X, unorderedSum F X ∂μ) - _ * (∫ X, coincidentSum β h e X ∂μ) = _
  change (∫ X, unorderedSum F X ∂μ) = _ at hf
  change (∫ X, coincidentSum β h e X ∂μ) = _ at hg
  rw [hf,hg]
  simp only [F,G,markedContact,ContinuousMap.coe_mk,vorticityValues,one_apply,one_mul,
    diagonalContact,← mul_sum]
  field_simp

theorem unorderedBulk_eq {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (h : ℝ) (e : Point) :
    unorderedBulk N h e β = (N:ℂ)^2/2 * physicalBulk N h β := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hf := unordered_average hb hs he (fun m => midpointObservable N m β h e)
    (fun _ hm hn => bulk_swap hb hs he hm hn h e)
  unfold unorderedBulk unorderedSum
  rw [closedAverage_eq hb hs he,hf,physicalBulk]
  have hsum := sum_congr (s₁ := Ico 1 N) rfl (fun m hm =>
    midpointObservable_probability N m β h e hb he hs (mem_Ico.mp hm).1 (mem_Ico.mp hm).2)
  rw [hsum]
  field_simp

theorem correlationDenominator_eq {N : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (hs : 6 ≤ N) (he : Even N) (h : ℝ) (ρ : ℝ → ℝ) (e : Point) :
    correlationDenominator N l h ρ e = (N:ℂ)^2/2 * angularBulk N l h ρ := by
  rw [correlationDenominator, angularBulk,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun β hb => ?_
  rw [unorderedBulk_eq ⟨hl.trans_lt hb.1,hb.2⟩ hs he,mul_left_comm]

theorem rescaled_correlation {N : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (hs : 6 ≤ N) (he : Even N) (h : ℝ) (ρ : ℝ → ℝ) (e : Point) :
    (N:ℂ) * finiteCorrelation N l h ρ e = angularContact N l h ρ e / angularBulk N l h ρ := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnum : (∫ β in Set.Ioo l Real.pi, (ρ β:ℂ) * unorderedContact N h e β) =
      (N:ℂ)/2 * angularContact N l h ρ e := by
    rw [angularContact,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun β hb => ?_
    rw [unorderedContact_eq ⟨hl.trans_lt hb.1,hb.2⟩ hs he,mul_left_comm]
  rw [finiteCorrelation,hnum,correlationDenominator_eq hl hs he,← mul_div_assoc,← mul_assoc,
    show (N:ℂ)*((N:ℂ)/2) = (N:ℂ)^2/2 by ring,mul_div_mul_left _ _ (by positivity)]

/-- Theorem S38.20 in the normalization of the conditional correlation.
There is no requirement that the finite denominators be nonzero. The
proof establishes this eventually, for every nonzero real field. -/
theorem conditional_correlation_limit {N : ℕ → ℕ} {l a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 ≤ l) (hr : l < Real.pi) (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Set.Ioo l Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hz : zeroAngleCondition l q ρ) (e : Point) :
    (∀ᶠ n in atTop, correlationDenominator (N n) l h ρ e ≠ 0) ∧
    Tendsto (fun n => (N n:ℂ) * finiteCorrelation (N n) l h ρ e)
      atTop (𝓝 (rotorCorrelation q h)) := by
  obtain ⟨hne,hlim⟩ := integrated_even_ratio hN he hl hr ha hq hh hm hi ht hz e
  have h6 := hN.eventually (eventually_ge_atTop 6)
  constructor
  · filter_upwards [hne,h6,he] with n hn hs hev
    rw [correlationDenominator_eq hl hs hev]
    have hN' : (N n:ℂ) ≠ 0 := by exact_mod_cast (show N n ≠ 0 by omega)
    exact mul_ne_zero (by positivity) hn
  · refine hlim.congr' ?_
    filter_upwards [h6,he] with n hs hev
    exact (rescaled_correlation hl hs hev h ρ e).symm

end Pendulum.Spherical
