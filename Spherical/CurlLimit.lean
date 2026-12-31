module

public import Spherical.WedgeEstimate
public import Spherical.ContactLimit
public import Spherical.MeanLimit

/-!
# The uncentered vorticity product at separated marks

The angular momentum of a marked edge is the cross product of
its two endpoints. Each component is a difference of two products
of coordinates, so both cancellations occur inside the trace.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

def curlProduct {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) : ℝ :=
  (markEdge β X 0).curl 0 ⬝ᵥ (markEdge β X m).curl 0

@[fun_prop] theorem curlProduct_continuous (N m : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => curlProduct m β X) := by
  simp only [curlProduct, MarkEdge.curl_dot, MarkEdge.centered, MarkEdge.mid, MarkEdge.jump, markEdge]
  fun_prop

def cartesian (i : Fin 3) : Point := ⟨axis i,by simp⟩

def angularMomentum {N : ℕ} (k : ℕ) (i : Fin 3) (X : Polygon N) :=
  wedgeValue k (coordFun (cartesian (i+1))) (coordFun (cartesian (i+2))) X

private theorem curl_component {N : ℕ} (k : ℕ) (β : ℝ) (i : Fin 3) (X : Polygon N) :
    (((markEdge β X k).curl 0 i:ℝ):ℂ) = (polygonRadius β:ℂ)^2 * angularMomentum k i X := by
  have hc (v w : Fin 3 → ℝ) :
      (v ⨯₃ w) i = v (i+1)*w (i+2)-v (i+2)*w (i+1) := by fin_cases i <;> rfl
  simp only [MarkEdge.curl,hc,MarkEdge.centered,sub_zero,MarkEdge.mid,MarkEdge.jump,markEdge,
    angularMomentum,wedgeValue,coordFun,cartesian,ContinuousMap.coe_mk,axis_inner,
    PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  push_cast
  ring

theorem curlProduct_eq {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) :
    (curlProduct m β X:ℂ) = (polygonRadius β:ℂ)^4 *
      ∑ i : Fin 3, angularMomentum 0 i X * angularMomentum m i X := by
  rw [curlProduct,dotProduct,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul,curl_component,curl_component]; ring

variable {N m : ℕ → ℕ} {β h : ℕ → ℝ} {ξ x h₀ : ℝ}
  (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
  (hN : Tendsto N atTop atTop) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
  (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
  (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
  (hh : Tendsto h atTop (𝓝 h₀))

include hN hx hy hξ hm hs hh in
private theorem angularMomentum_limit (i : Fin 3) :
    Tendsto (fun n => (N n:ℂ) * ∫ X, angularMomentum 0 i X * angularMomentum (m n) i X *
      vertexObservable (N n) (m n) (β n) (h n) north X
      ∂closedPathMeasure (β n) (hb n) (N n) (h6 n)) atTop (𝓝 0) := by
  have hle := (marks_interior hN hx hy hm).mono fun _ h => h.2.le
  have hm' := complement_fraction hN hle hm
  have hy' := sub_pos.mpr hy
  obtain ⟨hd,hk,_⟩ := arc_scaling hN hx hξ hm hs
  have hj := (arc_scaling hN hy' hξ hm' hs).2.1
  have ha := physical_field_limit hN hx hm hd hh
  have hb' := physical_field_limit (m := N-m) hN hy' hm' hd hh.neg
  obtain ⟨M,hM⟩ := wedge_trace_bound hN hx hy hξ hm hs ha hb' (cartesian (i+1)) (cartesian (i+2))
  have H := ((hs.pow 2).mul (hd.pow 2)).const_mul M
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [hle,hM,hk.eventually (eventually_ge_atTop 3),hj.eventually (eventually_ge_atTop 3)]
    with n hn hM' hk' hj'
  simp only [Pi.sub_apply,sub_sub_cancel] at hM' hj'
  rw [← vertexPhase_physical _ _ _ _ _ hn, norm_mul,Complex.norm_natCast]
  unfold angularMomentum
  rw [wedge_integral _ _ _ (hb n) (h6 n) _ _ _ _ (by omega) (by omega)]
  refine (mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

include hN hx hy hξ hm hs hh in
theorem curlProduct_limit :
    Tendsto (fun n => (N n:ℂ) * weightedVertex (m n) (β n) (h n) north (hb n) (h6 n)
      (curlProduct (m n) (β n))) atTop (𝓝 0) := by
  have hd := (arc_scaling hN hx hξ hm hs).1
  have ht := ((physical_radius_limit hd).ofReal.pow 4).mul
    (tendsto_finsetSum Finset.univ fun i _ => angularMomentum_limit hb h6 hN hx hy hξ hm hs hh i)
  rw [Finset.sum_const_zero,mul_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  have hi (i : Fin 3) : Integrable (fun X => angularMomentum 0 i X * angularMomentum (m n) i X *
      vertexObservable (N n) (m n) (β n) (h n) north X)
      (closedPathMeasure (β n) (hb n) (N n) (h6 n)) :=
    Continuous.integrable_of_hasCompactSupport (by unfold angularMomentum wedgeValue; fun_prop)
      (.of_compactSpace _)
  unfold weightedVertex
  simp_rw [curlProduct_eq, mul_assoc ((polygonRadius (β n):ℂ)^4), Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i),← Finset.mul_sum]
  ring

end Pendulum.Spherical
