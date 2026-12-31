module

public import Spherical.VertexMeasure

/-!
# A common source on the two arcs

Adding c to both fields introduces the phase of the sum of the N unit
vectors. This formula is in the original physical directions, before
the transformation to the slow walk. The physical mean has an additional
factor r/N where r is the polygon radius. The integral with a general
continuous insertion is an entire function of a scalar complex source,
by differentiation in the Banach algebra of continuous path functions.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory NormedSpace Finset
open scoped RealInnerProductSpace

local instance {N : ℕ} : NormedAlgebra ℚ C(Polygon N,ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ C(Polygon N,ℂ)

/-- Projection of the sum of all unit directions. -/
def directionSum (N : ℕ) (e : Point) (X : Polygon N) : ℝ :=
  ∑ i, ⟪e.val, (X i).val⟫

/-- Projection of the mean of the physical vertices. -/
def axisMean (N : ℕ) (β : ℝ) (e : Point) (X : Polygon N) : ℝ :=
  (∑ i, polygonRadius β * ⟪e.val, (X i).val⟫) / N

/-- The exponent coefficient for a source in direction e. -/
def directionGenerator (N : ℕ) (e : Point) : C(Polygon N,ℂ) :=
  ⟨fun X => Complex.I * ↑(directionSum N e X), by unfold directionSum; fun_prop⟩

/-- A physical vertex phase for two independent real arc fields. -/
def vertexPhase (N m : ℕ) (a b : ℝ) (e : Point) : C(Polygon N,ℂ) :=
  ⟨fun X => Complex.exp (Complex.I *
    ↑(∑ i : Fin N, (if i.val < m then a else b) * ⟪e.val, (X i).val⟫)), by fun_prop⟩

private theorem vertexPhase_product (N m : ℕ) (a b : ℝ) (e : Point) :
    vertexPhase N m a b e = (jointProduct (fun i : Fin N =>
      phaseFun (2 * (if i.val < m then a else b)))).comp (rotatePath N (frame e)) := by
  ext X
  rw [vertexPhase, ContinuousMap.coe_mk, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    ContinuousMap.comp_apply, jointProduct_apply]
  refine prod_congr rfl fun i _ => ?_
  rw [phaseFun_apply]
  change _ = Complex.exp (scale _ * ↑(height (act (frame e) (X i))))
  rw [height_frame]
  congr 1
  unfold scale
  push_cast
  ring

private theorem fields_ofFn (N m : ℕ) (a b : ℝ) (hm : m ≤ N) :
    List.ofFn (fun i : Fin N => 2 * (if i.val < m then a else b)) = vertexFields N m a b := by
  unfold vertexFields
  apply List.ext_getElem (by simp [Nat.add_sub_of_le hm])
  intro j h₁ h₂
  rw [List.getElem_ofFn, List.getElem_append]
  split <;> simp_all

theorem source_angle {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi) :
    0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]

/-- The two independent arc fields are realized on the same finite
closed path measure, along any physical axis. -/
theorem vertexPhase_trace (N m : ℕ) (δ a b : ℝ) (e : Point)
    (hd : 0 < δ ∧ δ < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : m ≤ N) :
    (∫ X, vertexPhase N m a b e X ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs) =
      vertexTrace N m δ a b := by
  rw [closedPathMeasure_integral, vertexPhase_product, jointIntegral_rotate, jointIntegral_product]
  have hw : (List.ofFn fun i : Fin N =>
      Weight.ofC (phaseFun (2 * (if i.val < m then a else b)))) =
      (vertexFields N m a b).map (fun b => Weight.ofC (phaseFun b)) := by
    rw [← fields_ofFn N m a b hm, List.map_ofFn]
    rfl
  rw [hw, closedWalk_trace _ (source_angle hd) _ (by simpa [vertexFields,Nat.add_sub_of_le hm]),
    walkMatrix, List.map_map]
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase := funext phase_matrix
  rw [e, vertex_fields_trace _ _ _ _ _ hd he hs hm]

/-- Adding the same real field to both arcs leaves the difference of
the two fields at the marks unchanged. -/
theorem vertexPhase_shift (N m : ℕ) (a b c : ℝ) (e : Point) :
    vertexPhase N m (a+c) (b+c) e =
      exp ((c:ℂ) • directionGenerator N e) * vertexPhase N m a b e := by
  ext X
  have he : exp ((c:ℂ) • directionGenerator N e) X =
      Complex.exp ((c:ℂ) * (Complex.I * ↑(directionSum N e X))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact map_exp (ContinuousMap.evalAlgHom ℂ ℂ X)
      (show Continuous (fun f : C(Polygon N,ℂ) => f X) by fun_prop) ((c:ℂ) • directionGenerator N e)
  rw [mul_apply, he, vertexPhase, vertexPhase, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    ← Complex.exp_add]
  congr 1
  have hi (i : Fin N) : (if i.val < m then a+c else b+c) =
      (if i.val < m then a else b) + c := by split <;> rfl
  simp only [hi, add_mul, sum_add_distrib, ← mul_sum, directionSum, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- The complex characteristic function with a fixed insertion. -/
def sourceIntegral (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hs : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (e : Point) (z : ℂ) : ℂ :=
  ∫ X, Complex.exp (z * (Complex.I * ↑(directionSum N e X))) * F X ∂closedPathMeasure β hb N hs

theorem sourceIntegral_joint (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hs : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (e : Point) (z : ℂ) :
    sourceIntegral β hb N hs F e z = jointIntegral β hb N hs (exp (z • directionGenerator N e) * F) := by
  rw [sourceIntegral, ← closedPathMeasure_integral]
  refine integral_congr_ae (.of_forall fun X => ?_)
  rw [mul_apply, Complex.exp_eq_exp_ℂ]
  exact congrArg (· * F X) (map_exp (ContinuousMap.evalAlgHom ℂ ℂ X)
    (show Continuous (fun f : C(Polygon N,ℂ) => f X) by fun_prop) (z • directionGenerator N e)).symm

theorem sourceIntegral_hasDerivAt (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hs : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (e : Point) (z : ℂ) :
    HasDerivAt (sourceIntegral β hb N hs F e)
      (sourceIntegral β hb N hs (directionGenerator N e * F) e z) z := by
  have he := ((jointIntegral β hb N hs).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_exp_smul_const (directionGenerator N e) z).mul_const F))
  rw [show sourceIntegral β hb N hs F e =
    (fun w => jointIntegral β hb N hs (exp (w • directionGenerator N e) * F)) from
      funext (sourceIntegral_joint β hb N hs F e), sourceIntegral_joint, ← mul_assoc]
  exact he

/-- The source derivative includes the factor i and the full sum of
unit directions, with no radius or normalization factor. -/
def vertexSourceDerivative (N m : ℕ) (δ a b : ℝ) (e : Point)
    (hd : 0 < δ ∧ δ < Real.pi) (hs : 6 ≤ N) : ℂ :=
  ∫ X, Complex.I * ↑(directionSum N e X) * vertexPhase N m a b e X
    ∂closedPathMeasure (Real.pi-δ) (source_angle hd) N hs

theorem vertexTrace_hasDerivAt (N m : ℕ) (δ a b : ℝ) (e : Point)
    (hd : 0 < δ ∧ δ < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : m ≤ N) :
    HasDerivAt (fun c : ℝ => vertexTrace N m δ (a+c) (b+c))
      (vertexSourceDerivative N m δ a b e hd hs) 0 := by
  have ht := (sourceIntegral_hasDerivAt _ (source_angle hd) N hs
    (vertexPhase N m a b e) e ((0:ℝ):ℂ)).comp_ofReal
  have eq (c : ℝ) : vertexTrace N m δ (a+c) (b+c) =
      sourceIntegral _ (source_angle hd) N hs (vertexPhase N m a b e) e (c:ℂ) := by
    rw [← vertexPhase_trace N m δ _ _ e hd he hs hm, vertexPhase_shift,
      closedPathMeasure_integral, sourceIntegral_joint]
  rw [funext eq]
  simpa only [sourceIntegral, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    vertexSourceDerivative, mul_apply, directionGenerator, ContinuousMap.coe_mk] using ht

end Pendulum.Spherical
