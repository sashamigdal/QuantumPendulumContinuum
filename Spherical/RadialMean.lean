module

public import Spherical.CurlLimit
public import Spherical.FieldIntegral

/-!
# Projected means at the two marked vertices

Expand x·P(y)A − y·P(x)A in Cartesian components. This gives exactly
two families of endpoint insertions. The arguments are the original
physical directions, so the parity change belongs to the trace.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset
open scoped RealInnerProductSpace

def component (i : Fin 3) := coordFun (cartesian i)

@[simp] theorem component_apply (i : Fin 3) (x : Point) :
    component i x = (x.val i : ℂ) := by
  simp [component,coordFun,cartesian]

def projectionEntry (i j : Fin 3) : C(Point,ℂ) :=
  (if i=j then 1 else 0) - component i * component j

private theorem sum_inner (x y : Space) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

theorem projectionEntry_action (i : Fin 3) (y : Point) (A : Space) :
    (∑ j, (A j:ℂ) * projectionEntry i j y) = ((A - ⟪y.val,A⟫ • y.val) i:ℂ) := by
  have hd (j : Fin 3) : (if i=j then (1:C(Point,ℂ)) else 0) y = if i=j then 1 else 0 := by
    split <;> rfl
  simp only [projectionEntry, sub_apply,hd,mul_apply,
    component_apply,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,
    ite_true,sum_inner,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  push_cast
  rw [sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

private theorem projection_sum (x y : Point) (A : Space) :
    (∑ i, ∑ j, (A j:ℂ) * (component i x * projectionEntry i j y)) =
      (⟪x.val,A - ⟪y.val,A⟫ • y.val⟫:ℂ) := by
  rw [sum_inner,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, ← component_apply, ← projectionEntry_action,mul_sum]
  exact sum_congr rfl fun j _ => by ring

def radialWeight {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) :=
  MarkEdge.radial (cyclePolygon N X 0).val (cyclePolygon N X m).val (polygonMean β X)

@[fun_prop] theorem radialWeight_continuous (N m : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => radialWeight m β X) := by
  unfold radialWeight MarkEdge.radial
  fun_prop

def meanIntegrand {N : ℕ} (m : ℕ) (β h : ℝ) (j : Fin 3) (A F : C(Point,ℂ)) (X : Polygon N) :=
  (axisMean N β (cartesian j) X : ℂ) * endpointObservable N m β h A F X

theorem meanIntegrand_integrable {N : ℕ} (m : ℕ) (β h : ℝ) (j : Fin 3) (A F : C(Point,ℂ))
    (μ : Measure (Polygon N)) [IsFiniteMeasure μ] : Integrable (meanIntegrand m β h j A F) μ :=
  Continuous.integrable_of_hasCompactSupport (by unfold meanIntegrand axisMean; fun_prop)
    (.of_compactSpace _)

theorem radialWeight_eq {N : ℕ} (m : ℕ) (β h : ℝ) (X : Polygon N) :
    (radialWeight m β X:ℂ) * vertexObservable N m β h north X =
      ∑ i, ∑ j, (meanIntegrand m β h j (component i) (projectionEntry i j) X -
        meanIntegrand m β h j (projectionEntry i j) (component i) X) := by
  rw [radialWeight, MarkEdge.radial_project,Complex.ofReal_sub,← projection_sum,← projection_sum,
    sub_mul,Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : axisMean N β (cartesian j) X = polygonMean β X j := by
    rw [← polygonMean_axis,cartesian,axis_inner]
  simp only [meanIntegrand,h₁,endpointObservable,mul_apply,ContinuousMap.coe_mk]
  ring

theorem radial_integral {N : ℕ} (m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) :
    (N:ℂ) * weightedVertex m β h north hb hs (radialWeight m β) =
      ∑ i, ∑ j, ((N:ℂ) * (∫ X, meanIntegrand m β h j (component i) (projectionEntry i j) X
        ∂closedPathMeasure β hb N hs) - (N:ℂ) *
        ∫ X, meanIntegrand m β h j (projectionEntry i j) (component i) X
        ∂closedPathMeasure β hb N hs) := by
  have hi (j : Fin 3) (A F : C(Point,ℂ)) := meanIntegrand_integrable m β h j A F (closedPathMeasure β hb N hs)
  have hd (i j : Fin 3) := (hi j (component i) (projectionEntry i j)).sub'
    (hi j (projectionEntry i j) (component i))
  unfold weightedVertex
  simp_rw [radialWeight_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hd i j),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hd i j),mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_sub (hi _ _ _) (hi _ _ _), mul_sub]

end Pendulum.Spherical
