module

public import Spherical.ContactIntegral

/-!
# Rotational invariance of the two marked contacts

Although a single cross product changes orientation under reflection,
the paired contacts are scalars. The result therefore holds for every
orthogonal frame and for every unit vector in the vertex phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped RealInnerProductSpace Matrix

theorem cyclePolygon_rotate {N : ℕ} (hn : 0 < N) (g : Frame) (X : Polygon N) (k : ℕ) :
    cyclePolygon N (rotatePath N g X) k = act g (cyclePolygon N X k) := by
  simp [cyclePolygon,Nat.mod_lt k hn,rotatePath]

theorem pairWeight_rotate {N : ℕ} (hn : 0 < N) (m : ℕ) (β : ℝ) (g : Frame) (X : Polygon N) :
    pairWeight m β (rotatePath N g X) = pairWeight m β X := by
  have dot (v w : Space) : v.ofLp ⬝ᵥ w.ofLp = ⟪v,w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hmean : polygonMean β (rotatePath N g X) = g.val (polygonMean β X) := by
    simp only [polygonMean,rotatePath,ContinuousMap.coe_mk,act_val,map_smul,map_sum]
  let u (k : ℕ) := markEdge β X k
  let v (k : ℕ) := markEdge β (rotatePath N g X) k
  have h₁ (k : ℕ) : (v k).jump = g.val (u k).jump := by
    simp only [v,u,MarkEdge.jump,markEdge,cyclePolygon_rotate hn,act_val,map_sub,map_smul]
  have h₂ (k : ℕ) : (v k).centered (polygonMean β (rotatePath N g X)) =
      g.val ((u k).centered (polygonMean β X)) := by
    simp only [v,u,MarkEdge.centered,MarkEdge.mid,markEdge,cyclePolygon_rotate hn,act_val,hmean,
      map_sub,map_add,map_smul]
  have h₃ (k : ℕ) (a : ℝ) :
      a • (v k).jump - (N:ℝ)⁻¹ • ((v k).start - polygonMean β (rotatePath N g X)) =
      g.val (a • (u k).jump - (N:ℝ)⁻¹ • ((u k).start - polygonMean β X)) := by
    rw [h₁,hmean]
    simp only [u,v,markEdge,cyclePolygon_rotate hn,act_val,map_sub,map_smul]
  change (v 0).weight (v m) _ _ _ = (u 0).weight (u m) _ _ _
  simp only [MarkEdge.weight,MarkEdge.contact,MarkEdge.curl,cross_dot_cross]
  simp only [dot,h₃]
  simp only [h₁,h₂,Unitary.inner_map_map]

theorem paired_vertex_axis {N : ℕ} (m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) :
    weightedVertex m β h e hb hs (pairWeight m β) =
      weightedVertex m β h north hb hs (pairWeight m β) := by
  have hn : 0 < N := by omega
  let F : C(Polygon N,ℂ) := ⟨fun X => (pairWeight m β X:ℂ) * vertexObservable N m β h north X,
    by fun_prop⟩
  have ht : (∫ X, F (rotatePath N (frame e) X) ∂closedPathMeasure β hb N hs) =
      ∫ X, F X ∂closedPathMeasure β hb N hs := by
    have hp := closedPathMeasure_preserving β hb N hs (frame e)
    rw [← integral_map hp.measurable.aemeasurable F.continuous.aestronglyMeasurable, hp.map_eq]
  refine Eq.trans ?_ ht
  unfold weightedVertex
  refine integral_congr_ae (.of_forall fun X => ?_)
  have he (x : Point) : ⟪north.val,(act (frame e) x).val⟫ = ⟪e.val,x.val⟫ :=
    (axis_inner 0 _).trans (height_frame e x)
  simp only [F, ContinuousMap.coe_mk,pairWeight_rotate hn,vertexObservable,axisVertexQ,
    axisVertexHeight,cyclePolygon_rotate hn,he]

end Pendulum.Spherical
