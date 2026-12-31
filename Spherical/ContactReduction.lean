module

public import Spherical.ContactBound

/-!
# Reduction on the support of the closed polygon measure

The residual bound uses only the mean square of the rescaled polygon
mean N A. It applies even to neighbouring marks.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

def contactScale (β : ℝ) :=
  2 * Real.sqrt (polygonRadius β ^ 2 - 1/4) + |1-2*polygonRadius β|

theorem contactScale_nonneg (β : ℝ) : 0 ≤ contactScale β := by
  unfold contactScale
  positivity

theorem contactScale_limit : Tendsto contactScale (𝓝 Real.pi) (𝓝 0) := by
  have h : ContinuousAt polygonRadius Real.pi :=
    continuousAt_const.div (by fun_prop) (by simp)
  have h' : ContinuousAt contactScale Real.pi := by unfold contactScale; fun_prop
  have hπ : contactScale Real.pi = 0 := by norm_num [contactScale,polygonRadius]
  exact hπ ▸ h'.tendsto

theorem markEdge_bounds {N : ℕ} (β : ℝ) (X : Polygon N) (k : ℕ) (h : (markEdge β X k).regular) :
    ‖(markEdge β X k).mid‖ ≤ contactScale β ∧
    ‖(markEdge β X k).jump + (cyclePolygon N X k).val‖ ≤ contactScale β := by
  let u := markEdge β X k
  let x := (cyclePolygon N X k).val
  have hn : ‖u.start‖^2 = polygonRadius β ^ 2 := by
    simp [u,markEdge,norm_smul]
  have he : u.start = u.mid - (1/2:ℝ) • u.jump := by
    unfold MarkEdge.mid MarkEdge.jump
    module
  rw [he, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u.jump u.mid, h.2,
    norm_smul, h.1, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hn
  have hh : Real.sqrt (polygonRadius β ^ 2 - 1/4) = ‖u.mid‖ := by
    rw [show polygonRadius β ^ 2 - 1/4 = ‖u.mid‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  unfold contactScale
  rw [hh]
  constructor
  · change ‖u.mid‖ ≤ _
    linarith [norm_nonneg u.mid, abs_nonneg (1-2*polygonRadius β)]
  · change ‖u.jump + x‖ ≤ _
    rw [show u.jump + x = (2:ℝ) • u.mid + (1-2*polygonRadius β) • x by
      have ht : u.start = polygonRadius β • x := rfl
      rw [MarkEdge.jump, MarkEdge.mid, ht]
      module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, point_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num

/-- The increment, projected mean, and uncentered product of two curls. -/
def leadingWeight {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) : ℝ :=
  let u := markEdge β X 0
  let v := markEdge β X m
  (1/2 - (m:ℝ)/N)/2 * (u.increment v +
    MarkEdge.radial (cyclePolygon N X 0).val (cyclePolygon N X m).val (polygonMean β X)) -
    u.curl 0 ⬝ᵥ v.curl 0

private theorem scale_remainder {s a n : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hn : 1 ≤ n) :
    n * (8*s*a + (4*s*a + 2*a^2) + (s+2*a)^2 / n) ≤
    16*(s+1/n)*(1+n^2*a^2) := by
  have hn' : 0 < n := by linarith
  have h₁ : 12*s*(n*a) ≤ 12*s*(1+n^2*a^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n*a-1)]) (by positivity)
  have h₂ : (s+2*a)^2 ≤ 2*s + 8*(n*a^2) := by
    nlinarith [sq_nonneg (s-2*a), mul_le_mul_of_nonneg_right hn (sq_nonneg a)]
  have h₃ : n*a^2 = 1/n*(n^2*a^2) := by field_simp
  rw [mul_add, mul_div_cancel₀ _ hn'.ne']
  nlinarith only [h₁,h₂,h₃,hs,show 0 ≤ s*(n^2*a^2) by positivity,
    show 0 ≤ 1/n by positivity,show 0 ≤ n*a^2 by positivity]

theorem pairWeight_remainder {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (hm : m ≤ N) (hu : contactScale β ≤ 1) :
    ∀ᵐ X ∂closedPathMeasure β hb N hs, (N:ℝ) * |pairWeight m β X - leadingWeight m β X| ≤
      16*(contactScale β + 1/N)*(1+(N:ℝ)^2*‖polygonMean β X‖^2) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : |(1/2 - (m:ℝ)/N)/2| ≤ 1 := by
    have : (m:ℝ)/N ≤ 1 := (div_le_one (by linarith)).mpr (by exact_mod_cast hm)
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (m:ℝ)/N by positivity]
  filter_upwards [markEdge_regular hb hs, pairWeight_exact hb hs m] with X hX hw
  let u := markEdge β X 0
  let v := markEdge β X m
  let A := polygonMean β X
  let x := (cyclePolygon N X 0).val
  let y := (cyclePolygon N X m).val
  let k := (1/2 - (m:ℝ)/N)/2
  obtain ⟨hu₁,hu₂⟩ := markEdge_bounds β X 0 (hX 0)
  obtain ⟨hv₁,hv₂⟩ := markEdge_bounds β X m (hX m)
  have hb₁ := MarkEdge.meanTerm_bound (hX 0) (hX m) (point_norm _) (point_norm _) hu₂ hv₂ A
  have hb₂ := MarkEdge.curl_bound (hX 0) (hX m) hu₁ hv₁ A
  have hb₃ := MarkEdge.correction_bound (hX 0) (hX m) hu₁ hv₁ A N
  have he : pairWeight m β X - leadingWeight m β X =
      k * (u.meanTerm v A - MarkEdge.radial x y A) -
      (u.curl A ⬝ᵥ v.curl A - u.curl 0 ⬝ᵥ v.curl 0) - u.correction v A N := by
    rw [hw]
    simp only [leadingWeight,k,u,v,x,y,A]
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (scale_remainder (contactScale_nonneg β) hu hn)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ hb₂)) hb₃)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans hb₁

end Pendulum.Spherical
