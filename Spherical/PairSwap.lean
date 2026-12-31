module

public import Spherical.IncrementLimit
public import Spherical.ContactAxis
public import Spherical.PathProbability

/-!
# Exchange of the two physical contacts

Starting the loop at the other mark exchanges the outgoing edges
and reverses the sign of the arc imbalance. The paired weight is
unchanged. The reversed phase is the original phase measured along
the opposite axis, so rotational invariance gives equality after
integration.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace Matrix

theorem pairWeight_reroot {N m : ℕ} (hm : 0 < m) (hn : m < N) (β : ℝ) (X : Polygon N) :
    pairWeight (N-m) β (shiftPath N (N-m) X) = pairWeight m β X := by
  have hN : 0 < N := by omega
  have : NeZero N := ⟨hN.ne'⟩
  have hmean : polygonMean β (shiftPath N (N-m) X) = polygonMean β X := by
    unfold polygonMean
    congr 1
    apply Finset.sum_equiv (Equiv.subRight (Fin.ofNat N (N-m))) (by simp)
    intro i _
    rfl
  have hs (k : ℕ) : markEdge β (shiftPath N (N-m) X) k = markEdge β X (k+m) := by
    simp only [markEdge,reroot_vertex hm hn,show k+1+m=k+m+1 by omega]
  have he : markEdge β X N = markEdge β X 0 := by
    simp [markEdge,cyclePolygon,hN]
  have hc : 1/2 - (↑(N-m):ℝ)/N = -(1/2-(m:ℝ)/N) := by
    rw [Nat.cast_sub hn.le,sub_div,div_self (by positivity)]
    ring
  rw [pairWeight,hmean,hs,hs,zero_add,Nat.sub_add_cancel hn.le,he,hc,pairWeight,
    MarkEdge.weight,MarkEdge.weight,neg_neg,dotProduct_comm,add_comm (MarkEdge.contact _ _ _ _ _)]

theorem vertexObservable_reroot {N m : ℕ} (hm : 0 < m) (hn : m < N)
    (β h : ℝ) (e : Point) (X : Polygon N) :
    vertexObservable N (N-m) β h e (shiftPath N (N-m) X) =
      vertexObservable N m β h (antipode e) X := by
  rw [← vertexPhase_physical _ _ _ _ _ (Nat.sub_le _ _),Nat.sub_sub_self hn.le,
    reroot_phase hm hn,← show vertexObservable N m β (-h) e =
      vertexPhase N m (coupling N m β (-h)) (coupling N (N-m) β h) e by
        simpa only [neg_neg] using (vertexPhase_physical N m β (-h) e hn.le).symm]
  simp only [vertexObservable,ContinuousMap.coe_mk,axisVertexQ,axisVertexHeight,antipode_val,
    inner_neg_left,mul_neg,Finset.sum_neg_distrib,neg_div,neg_mul]
  congr 3
  ring

theorem contact_swap {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N)
    (he : Even N) (hm : 0 < m) (hn : m < N) (h : ℝ) (e : Point) :
    (∫ X, (pairWeight (N-m) β X:ℂ) * vertexObservable N (N-m) β h e X
      ∂closedPathProbability β hb N hs he) =
    (∫ X, (pairWeight m β X:ℂ) * vertexObservable N m β h e X
      ∂closedPathProbability β hb N hs he) := by
  let μ := closedPathProbability β hb N hs he
  let F (X : Polygon N) := (pairWeight (N-m) β X:ℂ) * vertexObservable N (N-m) β h e X
  have hc : Continuous F := by unfold F; fun_prop
  have hp := closedPathProbability_cyclic β hb N hs he (N-m)
  have hi := integral_map (μ := μ) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hi
  unfold F at hi
  simp_rw [pairWeight_reroot hm hn,vertexObservable_reroot hm hn] at hi
  refine hi.trans ?_
  rw [closedPathProbability_integral,closedPathProbability_integral]
  exact congrArg (· / _) ((paired_vertex_axis m β h (antipode e) hb hs).trans
    (paired_vertex_axis m β h e hb hs).symm)

end Pendulum.Spherical
