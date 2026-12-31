module

public import Spherical.DifferencePath

/-!
# A physical edge and a separated vertex

For the physical walk X take the slowly varying coordinate nⱼ = (−1)ʲ Xⱼ.
The outgoing increment n₁ − n₀ is therefore −X₁ − X₀. Antipodal
conjugation changes its sum of multipliers into a commutator. At the
second mark, the sign of the slow coordinate exactly cancels the
additional antipodal sign for odd separations.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory ContinuousLinearMap

/-- Change of phase convention inside a trace. -/
theorem rephase_trace (b : ℝ) {X : Op} (hX : TraceClass X) :
    diagonalTrace (rephase b b X) = diagonalTrace X := by
  rw [rephase,mul_assoc,(hX.right (phase b)).cyclic,mul_assoc,phase_cancel,mul_one]

theorem three_symmetric {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F : C(Point,ℂ)) (hm : 2 ≤ m) (hn : m < N) :
    (∫ X, A (cyclePolygon N X 0) * B (cyclePolygon N X 1) * F (cyclePolygon N X m) *
        vertexPhase N m a b north X ∂closedPathMeasure β hb N hs) =
      diagonalTrace (phase (a-b) * (vertexOp A * symmetricStep β a * vertexOp B * symmetricStep β a) *
        (symmetricStep β a ^ (m-2) * (phase (b-a) * vertexOp F * symmetricStep β b ^ (N-m)))) := by
  rw [three_integral _ _ _ _ _ _ _ _ hm hn,← three_gauge]
  exact (rephase_trace b (three_class _ _ _ hb hs _ _ _ hm hn)).symm

/-- The marked join for the second slow coordinate. -/
def outgoingJoin (m : ℕ) (δ a b : ℝ) (f : Point) : Op :=
  if m%2 = 0 then phase (b-a) * coordOp f
  else vertexForward δ a * phase (a-b) * coordOp f * vertexForward δ (-b)

/-- The trace represents a single edge difference divided by δ². -/
def outgoingTrace (N m : ℕ) (δ a b : ℝ) (e f : Point) : ℂ :=
  diagonalTrace (phase (a-b) * (markedPair δ a e * pair δ a ^ (m/2-1)) *
    (outgoingJoin m δ a b f * pair δ b ^ ((N-m)/2)))

private theorem odd_join (δ a b : ℝ) (f : Point) (hd : 0 < δ ∧ δ < Real.pi) :
    symmetricStep (Real.pi-δ) a * (phase (b-a) * coordOp f) * symmetricStep (Real.pi-δ) b =
      -(vertexForward δ a * phase (a-b) * coordOp f * vertexForward δ (-b)) := by
  rw [symmetric_parity _ _ hd,mul_assoc _ parity,← mul_assoc parity,parity_phase,neg_sub,
    mul_assoc (phase _),parity_coord]
  simp only [mul_neg,neg_mul,mul_assoc,parity_symmetric _ _ hd]

theorem outgoing_tail {N m : ℕ} (δ a b : ℝ) (f : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4)
    (he : Even N) (hm : 2 ≤ m) (hn : m < N) :
    ((-1:ℝ)^m) • (symmetricStep (Real.pi-δ) a ^ (m-2) *
      (phase (b-a) * coordOp f * symmetricStep (Real.pi-δ) b ^ (N-m))) =
      pair δ a ^ (m/2-1) * (outgoingJoin m δ a b f * pair δ b ^ ((N-m)/2)) := by
  have he' := Nat.even_iff.mp he
  by_cases h : m % 2 = 0
  · rw [outgoingJoin,ite_eq_left h,(Nat.even_iff.mpr h).neg_one_pow,one_smul,
      ← symmetric_square δ a hd,← symmetric_square δ b hd,← pow_mul,← pow_mul,
      show 2*(m/2-1)=m-2 by omega,show 2*((N-m)/2)=N-m by omega]
  · have hd' : 0 < δ ∧ δ < Real.pi := ⟨hd.1,by linarith [hd.2,Real.pi_pos]⟩
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    rw [outgoingJoin,ite_eq_right h,ho.neg_one_pow,neg_one_smul,
      show m-2=2*(m/2-1)+1 by omega,pow_succ,pow_mul,symmetric_square _ _ hd]
    have ht : symmetricStep (Real.pi-δ) b ^ (N-m) =
        symmetricStep (Real.pi-δ) b * pair δ b ^ ((N-m)/2) := by
      rw [← symmetric_square _ _ hd,← pow_mul,← pow_succ',show 2*((N-m)/2)+1=N-m by omega]
    rw [ht,← neg_eq_iff_eq_neg.mpr (odd_join δ a b f hd')]
    simp only [mul_assoc,neg_mul,mul_neg]


theorem three_symmetric_class {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F : C(Point,ℂ)) (hm : 2 ≤ m) (hn : m < N) :
    TraceClass (phase (a-b) * (vertexOp A * symmetricStep β a * vertexOp B * symmetricStep β a) *
      (symmetricStep β a ^ (m-2) * (phase (b-a) * vertexOp F * symmetricStep β b ^ (N-m)))) := by
  rw [← three_gauge]
  exact ((three_class _ _ _ hb hs _ _ _ hm hn).left _).right _

theorem diagonalTrace_add {A B : Op} (ha : TraceClass A) (hb : TraceClass B) :
    diagonalTrace (A+B) = diagonalTrace A + diagonalTrace B := by
  unfold diagonalTrace
  rw [← ha.summable.tsum_add hb.summable]
  exact tsum_congr fun i => inner_add_right _ _ _

theorem diagonalTrace_real (s : ℝ) (A : Op) :
    diagonalTrace (s • A) = (s : ℂ) * diagonalTrace A := by
  rw [← Complex.coe_smul,diagonalTrace,diagonalTrace]
  simp only [smul_apply,inner_smul_right,tsum_mul_left]

private theorem outgoing_sum {N m : ℕ} (δ a b : ℝ) (e f : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4)
    (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) :
    let S := symmetricStep (Real.pi-δ) a
    let R := S ^ (m-2) * (phase (b-a) * coordOp f * symmetricStep (Real.pi-δ) b ^ (N-m))
    (-((-1 : ℂ)^m)) * (diagonalTrace (phase (a-b) * (coordOp e * S * S) * R) +
      diagonalTrace (phase (a-b) * (S * coordOp e * S) * R)) =
      (δ : ℂ)^2 * outgoingTrace N m δ a b e f := by
  intro S R
  have hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by
    constructor <;> linarith [hd.1,hd.2,Real.pi_pos]
  have h1 : vertexOp 1 = 1 := Weight.matrix_one
  have hA := three_symmetric_class _ a b hp hs (coordFun e) 1 (coordFun f) hm hn
  have hB := three_symmetric_class _ a b hp hs 1 (coordFun e) (coordFun f) hm hn
  rw [h1,mul_one] at hA
  rw [h1,one_mul] at hB
  change TraceClass (phase (a-b) * (coordOp e * S * S) * R) at hA
  change TraceClass (phase (a-b) * (S * coordOp e * S) * R) at hB
  rw [← diagonalTrace_add hA hB,← add_mul,← mul_add,← add_mul]
  dsimp only [S]
  rw [
    symmetric_increment _ _ e hd,mul_smul_comm,smul_mul_assoc,diagonalTrace_real]
  have hR := outgoing_tail δ a b f hd he hm hn
  rw [outgoingTrace,mul_assoc (phase (a-b)) (markedPair _ _ _ * _),mul_assoc (markedPair _ _ _),← hR,mul_smul_comm,mul_smul_comm,
    diagonalTrace_real,← mul_assoc (phase (a-b)) (markedPair _ _ e)]
  dsimp only [R,S]
  push_cast
  ring


/-- Coordinate of the slowly varying direction on a physical polygon. -/
def slowCoord (N : ℕ) (e : Point) (X : Polygon N) (j : ℕ) : ℂ :=
  (-1:ℂ)^j * coordFun e (cyclePolygon N X j)

/-- Exact two-arc integral of one outgoing edge paired with a second
vertex, in arbitrary coordinate directions. -/
theorem outgoing_integral_trace {N m : ℕ} (δ a b : ℝ) (e f : Point)
    (hd : 0 < δ ∧ δ ≤ Real.pi/4) (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N)
    (hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) :
    (∫ X, (slowCoord N e X 1 - slowCoord N e X 0) * slowCoord N f X m *
        vertexPhase N m a b north X ∂closedPathMeasure (Real.pi-δ) hp N hs) =
      (δ : ℂ)^2 * outgoingTrace N m δ a b e f := by
  let W (A B : C(Point,ℂ)) (X : Polygon N) :=
    A (cyclePolygon N X 0) * B (cyclePolygon N X 1) * coordFun f (cyclePolygon N X m) *
      vertexPhase N m a b north X
  let μ := closedPathMeasure (Real.pi-δ) hp N hs
  have hw (A B : C(Point,ℂ)) : Integrable (W A B) μ :=
    (show Continuous (W A B) by unfold W; fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hA := three_symmetric _ a b hp hs (coordFun e) 1 (coordFun f) hm hn
  have hB := three_symmetric _ a b hp hs 1 (coordFun e) (coordFun f) hm hn
  have h1 : vertexOp 1 = 1 := Weight.matrix_one
  rw [h1,mul_one] at hA
  rw [h1,one_mul] at hB
  calc
    _ = ∫ X, -((-1:ℂ)^m) * (W (coordFun e) 1 X + W 1 (coordFun e) X) ∂μ := by
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [slowCoord,W,one_apply,pow_zero,pow_one]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_add (hw _ _) (hw _ _)]
      unfold W μ
      rw [hA,hB]
      exact outgoing_sum δ a b e f hd he hs hm hn

theorem outgoing_vertex_trace {N m : ℕ} (δ h : ℝ) (e f : Point)
    (hd : 0 < δ ∧ δ ≤ Real.pi/4) (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N)
    (hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) :
    (∫ X, (slowCoord N e X 1 - slowCoord N e X 0) * slowCoord N f X m *
        vertexObservable N m (Real.pi-δ) h north X ∂closedPathMeasure (Real.pi-δ) hp N hs) =
      (δ : ℂ)^2 * outgoingTrace N m δ
        (coupling N m (Real.pi-δ) h) (coupling N (N-m) (Real.pi-δ) (-h)) e f := by
  rw [← vertexPhase_physical _ _ _ _ _ hn.le]
  exact outgoing_integral_trace _ _ _ _ _ hd he hs hm hn hp

end Pendulum.Spherical
