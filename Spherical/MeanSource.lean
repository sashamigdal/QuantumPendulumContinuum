module

public import Spherical.VertexSource

/-!
# The mean momentum insertion

The physical radius appears once in each mean. The source couples to
the unit directions, so a physical mean is r/(iN) times its derivative.
At fixed N this identity holds with every continuous insertion and for
independent source and measurement axes. When the two axes agree, the
derivative acts directly on the finite two-arc trace.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset
open scoped RealInnerProductSpace

/-- The source identity for the physical mean A, allowing an arbitrary
continuous insertion F independent of the source parameter. -/
theorem axisMean_source (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hs : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (e : Point) :
    (∫ X, (axisMean N β e X : ℂ) * F X ∂closedPathMeasure β hb N hs) =
      (polygonRadius β : ℂ) / (Complex.I * N) * deriv (sourceIntegral β hb N hs F e) 0 := by
  rw [(sourceIntegral_hasDerivAt β hb N hs F e 0).deriv, sourceIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [zero_mul, Complex.exp_zero, one_mul, mul_apply, directionGenerator, ContinuousMap.coe_mk,
    axisMean, ← mul_sum, directionSum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

private theorem direction_sum_split (N m : ℕ) (a b : ℝ) (e : Point) (X : Polygon N)
    (hm : m ≤ N) :
    (∑ i : Fin N, (if i.val < m then a else b) * ⟪e.val, (X i).val⟫) =
      a * ∑ k ∈ range m, ⟪e.val, (cyclePolygon N X k).val⟫ +
      b * ∑ k ∈ range (N-m), ⟪e.val, (cyclePolygon N X (m+k)).val⟫ := by
  let f := fun k => (if k < m then a else b) * ⟪e.val, (cyclePolygon N X k).val⟫
  have hx (i : Fin N) : cyclePolygon N X i.val = X i := by
    simp [cyclePolygon, Nat.mod_eq_of_lt i.isLt]
  have he : (∑ i : Fin N, f i.val) = ∑ i ∈ range N, f i := Fin.sum_univ_eq_sum_range _ _
  have hd : (∑ i ∈ range N, f i) =
      (∑ i ∈ range m, f i) + ∑ i ∈ range (N-m), f (m+i) := by
    simpa only [Nat.add_sub_of_le hm] using sum_range_add f m (N-m)
  rw [hd] at he
  simp only [f,hx] at he
  rw [he, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [ite_eq_left (mem_range.mp hi)]
  · rw [ite_eq_right (by omega)]

/-- The physical couplings give precisely exp(i h N e·Qᵛ) on every
polygon, before integration. -/
theorem vertexPhase_physical (N m : ℕ) (β h : ℝ) (e : Point) (hm : m ≤ N) :
    vertexPhase N m (coupling N m β h) (coupling N (N-m) β (-h)) e =
      vertexObservable N m β h e := by
  ext X
  rw [vertexPhase, vertexObservable, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    direction_sum_split _ _ _ _ _ _ hm]
  congr 3
  unfold axisVertexQ axisVertexHeight coupling polygonRadius
  simp only [← mul_sum, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The common real source acting on the two arc fields in the trace is
the restriction of the complex source acting on the observable. -/
theorem sourceIntegral_vertex (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : m ≤ N) (c : ℝ) :
    sourceIntegral β hb N hs (vertexObservable N m β h e) e (c:ℂ) =
      vertexTrace N m (Real.pi-β) (coupling N m β h + c) (coupling N (N-m) β (-h) + c) := by
  have ht := vertexPhase_trace N m (Real.pi-β) (coupling N m β h + c) (coupling N (N-m) β (-h) + c)
    e (source_angle hb) he hs hm
  rw [vertexPhase_shift, vertexPhase_physical _ _ _ _ _ hm] at ht
  rw [sourceIntegral_joint, ← closedPathMeasure_integral]
  simpa only [sub_sub_cancel] using ht

/-- Exact finite trace identity with the projected physical mean
inserted in the vertex observable. -/
theorem axisMean_vertex_trace (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : m ≤ N) :
    (∫ X, (axisMean N β e X : ℂ) * vertexObservable N m β h e X ∂closedPathMeasure β hb N hs) =
      (polygonRadius β : ℂ) / (Complex.I * N) *
        deriv (fun c : ℝ => vertexTrace N m (Real.pi-β) (coupling N m β h + c)
          (coupling N (N-m) β (-h) + c)) 0 := by
  rw [axisMean_source, ← funext (sourceIntegral_vertex N m β h e hb he hs hm)]
  have ht := sourceIntegral_hasDerivAt β hb N hs (vertexObservable N m β h e) e ((0:ℝ):ℂ)
  rw [ht.comp_ofReal.deriv]
  simpa only [Complex.ofReal_zero] using congrArg ((polygonRadius β : ℂ) / (Complex.I * N) * ·)
    ht.deriv

end Pendulum.Spherical
