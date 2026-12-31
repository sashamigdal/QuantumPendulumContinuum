module

public import Spherical.IncrementTrace
public import Spherical.IncrementLimit

/-!
# Subtracting the first slow endpoint

The coordinate sum of the edge against its own slow endpoint is
1 − cos δ almost surely. Taking this term out of a short outgoing
arc leaves an endpoint displacement. Both the cancellation and the
operator identity hold before any absolute values are estimated.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

private theorem marked_edge {N m : ℕ} {δ : ℝ} (a b : ℝ) (e : Point) (B F : C(Point,ℂ))
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 2 ≤ m) (hn : m < N) :
    (∫ X, (coordFun e (cyclePolygon N X 0) + coordFun e (cyclePolygon N X 1)) *
        B (cyclePolygon N X 1) * F (cyclePolygon N X m) * vertexPhase N m a b north X
      ∂closedPathMeasure (Real.pi-δ) hb N hs) =
    diagonalTrace (edgeDiff δ a e * (vertexOp B * (physicalStep (Real.pi-δ) a ^ (m-1) *
      (vertexOp F * physicalStep (Real.pi-δ) b ^ (N-m))))) := by
  let W (U V : C(Point,ℂ)) (X : Polygon N) :=
    U (cyclePolygon N X 0) * V (cyclePolygon N X 1) * F (cyclePolygon N X m) *
      vertexPhase N m a b north X
  let μ := closedPathMeasure (Real.pi-δ) hb N hs
  have hw (U V : C(Point,ℂ)) : Integrable (W U V) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold W; fun_prop) (.of_compactSpace _)
  have hA := three_class _ a b hb hs (coordFun e) B F hm hn
  have hB := three_class _ a b hb hs 1 (coordFun e * B) F hm hn
  calc
    _ = ∫ X, (W (coordFun e) B X + W 1 (coordFun e * B) X) ∂μ := by
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [W,one_apply,mul_apply,one_mul,add_mul]
    _ = _ := by
      rw [integral_add (hw _ _) (hw _ _)]
      unfold W μ
      rw [three_integral _ _ _ _ _ _ _ _ hm hn,three_integral _ _ _ _ _ _ _ _ hm hn,
        ← diagonalTrace_add hA hB,physicalThree,physicalThree,vertexOp_mul,
        show vertexOp 1 = 1 from Weight.matrix_one,edgeDiff,
        show m-1 = (m-2)+1 by omega,pow_succ']
      simp only [one_mul,mul_assoc,add_mul]
      rfl

theorem outgoing_edge {N m : ℕ} {δ : ℝ} (a b : ℝ) (e : Point)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 2 ≤ m) (hn : m < N) :
    outgoingIntegral m (Real.pi-δ) a b e e hb hs =
      (-1:ℂ)^(m-1) * diagonalTrace (edgeDiff δ a e *
        (physicalStep (Real.pi-δ) a ^ (m-1) * (coordOp e * physicalStep (Real.pi-δ) b ^ (N-m)))) := by
  have h := marked_edge a b e 1 (coordFun e) hb hs hm hn
  rw [show vertexOp 1 = 1 from Weight.matrix_one,one_mul] at h
  change _ = _ * diagonalTrace (_ * (_ * (vertexOp (coordFun e) * _)))
  rw [← h,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have he : (-1:ℂ)^m = (-1:ℂ)^(m-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  simp only [outgoingValue,slowCoord,he,pow_zero,pow_one,one_apply]
  ring

/-- The edge paired with its own endpoint, keeping exactly the original
phase and arc lengths. -/
def localEdgeIntegral {N : ℕ} (m : ℕ) (β a b : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) :=
  ∫ X, outgoingValue 1 e e X * vertexPhase N m a b north X ∂closedPathMeasure β hb N hs

private theorem local_edge {N m : ℕ} {δ : ℝ} (a b : ℝ) (e : Point)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 2 ≤ m) (hn : m < N) :
    localEdgeIntegral m (Real.pi-δ) a b e hb hs =
      diagonalTrace (edgeDiff δ a e * (coordOp e *
        (physicalStep (Real.pi-δ) a ^ (m-1) * physicalStep (Real.pi-δ) b ^ (N-m)))) := by
  have h := marked_edge a b e (coordFun e) 1 hb hs hm hn
  rw [show vertexOp 1 = 1 from Weight.matrix_one,one_mul] at h
  change _ = diagonalTrace (_ * (vertexOp (coordFun e) * _))
  rw [← h]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [outgoingValue,slowCoord,pow_zero,pow_one,one_apply]
  ring

private theorem local_sum {N : ℕ} (X : Polygon N) {β : ℝ}
    (hx : ⟪(cyclePolygon N X 0).val,(cyclePolygon N X 1).val⟫ = Real.cos β) :
    ∑ i : Fin 3, outgoingValue 1 (cartesian i) (cartesian i) X =
      1 + (Real.cos β:ℂ) := by
  have hy : ⟪(cyclePolygon N X 1).val,(cyclePolygon N X 1).val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,point_norm,one_pow]
  rw [← hx,← Complex.ofReal_one]
  conv_rhs => lhs; rw [← hy]
  simp only [outgoingValue,slowCoord,pow_zero,pow_one,coordFun,cartesian,ContinuousMap.coe_mk,
    axis_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Complex.ofReal_sum,Complex.ofReal_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem local_edge_sum {N m : ℕ} {δ : ℝ} (h : ℝ)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 0 < m) (hn : m < N) :
    let a := coupling N m (Real.pi-δ) h
    let b := coupling N (N-m) (Real.pi-δ) (-h)
    ∑ i : Fin 3, localEdgeIntegral m (Real.pi-δ) a b (cartesian i) hb hs =
      (↑(1-Real.cos δ):ℂ) * vertexWalk N m (Real.pi-δ) h := by
  intro a b
  let μ := closedPathMeasure (Real.pi-δ) hb N hs
  have hi (i : Fin 3) : Integrable (fun X => outgoingValue 1 (cartesian i) (cartesian i) X *
      vertexPhase N m a b north X) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  unfold localEdgeIntegral
  rw [← integral_finsetSum _ (fun i _ => hi i),← vertexObservable_integral _ _ _ _ north hb hs hm hn,
    ← vertexPhase_physical _ _ _ _ _ hn.le,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [closedPathMeasure_edges _ hb N hs] with X hX
  have hx : ⟪(cyclePolygon N X 0).val,(cyclePolygon N X 1).val⟫ = Real.cos (Real.pi-δ) := by
    simp only [cyclePolygon,dite_eq_left (Nat.mod_lt _ (by omega : 0 < N))]
    exact hX _ _ (by simp)
  rw [← sum_mul,local_sum X hx,Real.cos_pi_sub,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_one,sub_eq_add_neg]

private theorem trace_sub_scaled {A B : Op} (ha : TraceClass A) (hb : TraceClass B)
    (s : ℂ) : diagonalTrace (A-s • B) = diagonalTrace A - s * diagonalTrace B := by
  unfold diagonalTrace
  simp only [sub_apply,smul_apply,inner_sub_right,inner_smul_right]
  rw [ha.summable.tsum_sub (hb.summable.mul_left _),tsum_mul_left]

theorem physical_class {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (a : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    TraceClass (physicalStep β a ^ m) := by
  rw [← physical_word]
  exact matrixWord_class _ hb _ (by simpa)

def shortEdge (m : ℕ) (δ a : ℝ) (e : Point) : Op :=
  physicalStep (Real.pi-δ) a ^ (m-1) * coordOp e -
    (-1:ℂ)^(m-1) • (coordOp e * physicalStep (Real.pi-δ) a ^ (m-1))

theorem outgoing_short {N m : ℕ} {δ : ℝ} (a b : ℝ) (e : Point)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 2 ≤ m) (hn : 6 ≤ N-m) :
    ‖outgoingIntegral m (Real.pi-δ) a b e e hb hs -
      localEdgeIntegral m (Real.pi-δ) a b e hb hs‖ =
      ‖diagonalTrace (edgeDiff δ a e * (shortEdge m δ a e * physicalStep (Real.pi-δ) b ^ (N-m)))‖ := by
  let D := edgeDiff δ a e
  let M := coordOp e
  let P := physicalStep (Real.pi-δ) a ^ (m-1)
  let Q := physicalStep (Real.pi-δ) b ^ (N-m)
  have hc : TraceClass Q := physical_class hb b hn
  have hh := trace_sub_scaled ((hc.left M).left P |>.left D) ((hc.left P).left M |>.left D)
    ((-1:ℂ)^(m-1))
  have h : (-1:ℂ)^(m-1)*(-1:ℂ)^(m-1) = 1 := by rw [← mul_pow]; simp
  rw [outgoing_edge _ _ _ _ _ hm (by omega),local_edge _ _ _ _ _ hm (by omega),
    shortEdge,sub_mul,smul_mul_assoc,mul_sub,mul_smul_comm,mul_assoc (coordOp e),
    mul_assoc (physicalStep _ _ ^ _),hh]
  conv_rhs =>
    rw [← one_mul ‖_‖,← (show ‖(-1:ℂ)^(m-1)‖ = 1 by simp),← norm_mul,mul_sub,
      ← mul_assoc ((-1:ℂ)^(m-1)),h,one_mul]

end Pendulum.Spherical
