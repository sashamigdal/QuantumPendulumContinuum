module

public import Spherical.DifferencePath

/-!
# Two insertions involving consecutive vertices

An independent multiplier at the start and end of each marked edge
gives a product of two arc operators. Keeping the multipliers together
allows cancellation in each arc before taking the trace.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset
open scoped RealInnerProductSpace

private def fourFactors (N m : ℕ) (a b : ℝ) (A B F G : C(Point,ℂ)) (i : Fin N) :=
  (if i.val = 0 then A else 1) * (if i.val = 1 then B else 1) *
    (if i.val = m then F else 1) * (if i.val = m+1 then G else 1) *
    phaseFun (2 * (if i.val < m then a else b))

def fourValue (N m : ℕ) (a b : ℝ) (A B F G : C(Point,ℂ)) (X : Polygon N) :=
  A (cyclePolygon N X 0) * B (cyclePolygon N X 1) * F (cyclePolygon N X m) *
    G (cyclePolygon N X (m+1)) * vertexPhase N m a b north X

theorem fourValue_integrable {N : ℕ} (m : ℕ) (a b : ℝ) (A B F G : C(Point,ℂ))
    (μ : Measure (Polygon N)) [IsFiniteMeasure μ] :
    Integrable (fourValue N m a b A B F G) μ :=
  Continuous.integrable_of_hasCompactSupport (by unfold fourValue; fun_prop) (.of_compactSpace _)

private theorem four_product {N m : ℕ} (a b : ℝ) (A B F G : C(Point,ℂ)) (X : Polygon N)
    (hm : 2 ≤ m) (hn : m+1 < N) :
    (∏ i, fourFactors N m a b A B F G i (X i)) = fourValue N m a b A B F G X := by
  simp only [fourFactors,fourValue,mul_apply,prod_mul_distrib,prod_at X 0 (by omega),
    prod_at X 1 (by omega),prod_at X m (by omega),prod_at X (m+1) hn]
  simp only [vertexPhase,ContinuousMap.coe_mk,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [phaseFun_apply, show ⟪north.val,(X i).val⟫ = height (X i) from axis_inner 0 _]
  congr 1
  unfold scale
  push_cast
  ring

private theorem four_list {N m : ℕ} (a b : ℝ) (A B F G : C(Point,ℂ))
    (hm : 2 ≤ m) (hn : m+1 < N) :
    List.ofFn (fourFactors N m a b A B F G) =
      (A * phaseFun (2*a)) :: (B * phaseFun (2*a)) ::
        (List.replicate (m-2) (phaseFun (2*a)) ++
          (F * phaseFun (2*b)) :: (G * phaseFun (2*b)) ::
          List.replicate (N-m-2) (phaseFun (2*b))) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hi'
  rw [List.getElem_ofFn]
  cases i with
  | zero => simp [fourFactors,show 0 < m by omega,show 0 ≠ m by omega]
  | succ i =>
    cases i with
    | zero => simp [fourFactors,show 1 < m by omega,show 1 ≠ m by omega,show m ≠ 0 by omega]
    | succ i =>
      rw [List.getElem_cons_succ,List.getElem_cons_succ,List.getElem_append]
      split
      next h =>
        rw [List.length_replicate] at h
        simp [fourFactors,show i+1+1 < m by omega,show i+1+1 ≠ m by omega,show i+1 ≠ m by omega]
      next h =>
        rw [List.length_replicate] at h
        rw [List.getElem_cons]
        split
        next h' =>
          rw [List.length_replicate] at h'
          simp [fourFactors,show i+1+1 = m by omega,show m ≠ 0 by omega,show m ≠ 1 by omega]
        next h' =>
          rw [List.length_replicate] at h'
          rw [List.getElem_cons]
          split
          next h'' =>
            rw [List.length_replicate] at h''
            simp [fourFactors,show i+1 = m by omega,show m ≠ 0 by omega]
          next h'' =>
            rw [List.length_replicate] at h''
            simp [fourFactors,show ¬ i+1+1 < m by omega,show i+1+1 ≠ m by omega,show i+1 ≠ m by omega]

def edgeArc (m : ℕ) (β a : ℝ) (A B : C(Point,ℂ)) :=
  vertexOp A * physicalStep β a * (vertexOp B * physicalStep β a) * physicalStep β a ^ (m-2)

theorem four_integral {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F G : C(Point,ℂ)) (hm : 2 ≤ m) (hn : m+1 < N) :
    (∫ X, fourValue N m a b A B F G X ∂closedPathMeasure β hb N hs) =
      diagonalTrace (edgeArc m β a A B * edgeArc (N-m) β b F G) ∧
    TraceClass (edgeArc m β a A B * edgeArc (N-m) β b F G) := by
  have hw : walkMatrix β (List.ofFn fun i => Weight.ofC (fourFactors N m a b A B F G i)) =
      edgeArc m β a A B * edgeArc (N-m) β b F G := by
    have eo : (List.ofFn fun i => Weight.ofC (fourFactors N m a b A B F G i)) =
        List.map Weight.ofC (List.ofFn (fourFactors N m a b A B F G)) := by rw [List.map_ofFn]; rfl
    rw [eo,walkMatrix,four_list _ _ _ _ _ _ hm hn,List.map_map]
    have ee : Weight.matrix ∘ Weight.ofC = vertexOp := rfl
    rw [ee]
    have h (c : ℝ) : vertexOp (phaseFun c) = phase c := phase_matrix _
    simp only [List.map_cons,List.map_replicate,List.map_append,vertexOp_mul,h,matrixWord,
      matrixWord_append,physical_word,edgeArc,physicalStep,mul_assoc]
  simp_rw [← hw,← four_product a b A B F G _ hm hn]
  rw [closedPathMeasure_product,closedWalk_trace β hb _ (by simpa)]
  exact ⟨rfl, matrixWord_class β hb _ (by simpa)⟩

end Pendulum.Spherical
