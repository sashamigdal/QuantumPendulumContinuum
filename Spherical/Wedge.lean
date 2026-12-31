module

public import Spherical.DoubleEdge

/-!
# Antisymmetric edge insertions

The physical angular momentum at an edge is the exterior product of
its endpoints. The components are antisymmetric combinations of two
successive vertex weights. The symmetric products at the initial
vertex cancel before the norm estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

def wedgeValue {N : ℕ} (k : ℕ) (A B : C(Point,ℂ)) (X : Polygon N) : ℂ :=
  A (cyclePolygon N X k) * B (cyclePolygon N X (k+1)) -
  B (cyclePolygon N X k) * A (cyclePolygon N X (k+1))

def wedgeArc (m : ℕ) (β a : ℝ) (A B : C(Point,ℂ)) : Op :=
  edgeArc m β a A B - edgeArc m β a B A

theorem edgeArc_hs {m : ℕ} (hm : 5 ≤ m) (β a : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (A B : C(Point,ℂ)) : HS (edgeArc m β a A B) := by
  unfold edgeArc
  rw [← physical_word]
  apply HS.left
  exact matrixWord_hs β hb _ (by rw [List.length_replicate]; omega)

theorem wedge_integral {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F G : C(Point,ℂ)) (hm : 5 ≤ m) (hn : 5 ≤ N-m) :
    (∫ X, wedgeValue 0 A B X * wedgeValue m F G X * vertexPhase N m a b north X
      ∂closedPathMeasure β hb N hs) =
      form (wedgeArc m β a A B) (wedgeArc (N-m) β b F G) := by
  let μ := closedPathMeasure β hb N hs
  have hi (U V W Z : C(Point,ℂ)) := fourValue_integrable m a b U V W Z μ
  have eq (U V W Z : C(Point,ℂ)) :
      (∫ X, fourValue N m a b U V W Z X ∂μ) = form (edgeArc m β a U V) (edgeArc (N-m) β b W Z) :=
    (four_integral β a b hb hs U V W Z (by omega) (by omega)).1
  have h₁ := edgeArc_hs hm β a hb A B
  have h₂ := edgeArc_hs hm β a hb B A
  have h₃ := edgeArc_hs hn β b hb F G
  have h₄ := edgeArc_hs hn β b hb G F
  rw [wedgeArc, wedgeArc, h₁.subL h₂ (h₃.closedSub h₄), h₁.subR h₃ h₄, h₂.subR h₃ h₄,
    ← eq, ← eq, ← eq, ← eq, ← integral_sub (hi A B F G) (hi A B G F),
    ← integral_sub (hi B A F G) (hi B A G F),
    ← integral_sub ((hi A B F G).sub' (hi A B G F)) ((hi B A F G).sub' (hi B A G F))]
  exact integral_congr_ae (.of_forall fun X => by simp only [wedgeValue,fourValue]; ring)

def symArc (m : ℕ) (β a : ℝ) (e : Point) :=
  (coordOp e * physicalStep β a + physicalStep β a * coordOp e) * physicalStep β a *
    physicalStep β a ^ (m-2)

theorem wedgeArc_eq (m : ℕ) (β a : ℝ) (e f : Point) :
    wedgeArc m β a (coordFun e) (coordFun f) =
      coordOp e * symArc m β a f - coordOp f * symArc m β a e := by
  have h : coordOp e * coordOp f = coordOp f * coordOp e := by
    change vertexOp (coordFun e) * vertexOp (coordFun f) = vertexOp (coordFun f) * vertexOp (coordFun e)
    rw [← vertexOp_mul, ← vertexOp_mul, mul_comm (coordFun e)]
  unfold wedgeArc edgeArc symArc
  change coordOp e * _ * (coordOp f * _) * _ - coordOp f * _ * (coordOp e * _) * _ = _
  simp only [mul_add, add_mul, ← mul_assoc, h]
  abel

end Pendulum.Spherical
