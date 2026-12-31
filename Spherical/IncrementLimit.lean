module

public import Spherical.DifferenceLimit
public import Spherical.CurlLimit
public import Spherical.PathCyclic

/-!
# The antisymmetric increment at the two marked vertices

For the second edge, start the same closed polygon at the second
mark and exchange the two arc fields. The two terms from the
unshifted vertices cancel when the edge observables are subtracted.
Taking the Cartesian sum then restores the physical dot product.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Finset
open scoped RealInnerProductSpace Matrix

def incrementWeight {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) : ℝ :=
  (markEdge β X 0).increment (markEdge β X m)

@[fun_prop] theorem incrementWeight_continuous (N m : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => incrementWeight m β X) := by
  unfold incrementWeight MarkEdge.increment markEdge
  fun_prop

private theorem reroot_index {N m : ℕ} [NeZero N] (hm : 0 < m) (hn : m < N) (i : Fin N) :
    i - Fin.ofNat N (N-m) = i + Fin.ofNat N m := by
  have h : Fin.ofNat N m + Fin.ofNat N (N-m) = 0 := by
    apply Fin.ext
    simp only [Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (show N-m<N by omega),
      Nat.add_sub_of_le hn.le,Nat.mod_self,Fin.val_zero]
  rw [sub_eq_iff_eq_add,add_assoc,h,add_zero]

theorem reroot_phase {N m : ℕ} (hm : 0 < m) (hn : m < N)
    (a b : ℝ) (e : Point) (X : Polygon N) :
    vertexPhase N (N-m) b a e (shiftPath N (N-m) X) = vertexPhase N m a b e X := by
  have : NeZero N := ⟨by omega⟩
  simp only [vertexPhase,ContinuousMap.coe_mk]
  congr 3
  refine sum_equiv (Equiv.addRight (Fin.ofNat N m)) (by simp) ?_
  intro i _
  rw [shiftPath_apply,reroot_index hm hn]
  change (if i.val < N-m then b else a) * _ =
    (if (i+Fin.ofNat N m).val < m then a else b) * _
  congr 1
  rw [Fin.val_add,show (Fin.ofNat N m).val = m from Nat.mod_eq_of_lt hn]
  by_cases h : i.val < N-m
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]

theorem reroot_vertex {N m : ℕ} (hm : 0 < m) (hn : m < N) (j : ℕ) (X : Polygon N) :
    cyclePolygon N (shiftPath N (N-m) X) j = cyclePolygon N X (j+m) := by
  have : NeZero N := ⟨by omega⟩
  have h (k : ℕ) : k % N < N := Nat.mod_lt _ (by omega)
  rw [cyclePolygon,cyclePolygon,dite_eq_left (h j),dite_eq_left (h (j+m)),shiftPath_apply,
    reroot_index hm hn]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Fin.ofNat,Nat.add_mod]

private theorem mark_sign {N m : ℕ} (he : Even N) (hn : m < N) :
    evenMark (N-m) = evenMark m := by
  have := Nat.even_iff.mp he
  rw [evenMark,evenMark,show (N-m)%2=m%2 by omega]

def separationSign (even : Bool) : ℂ := if even then 1 else -1

theorem separationSign_eq (m : ℕ) : separationSign (evenMark m) = (-1:ℂ)^m := by
  by_cases h : m%2=0
  · simp [separationSign,evenMark,h,(Nat.even_iff.mpr h).neg_one_pow]
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    simp [separationSign,evenMark,h,ho.neg_one_pow]


theorem incrementWeight_eq {N m : ℕ} (β : ℝ) (he : Even N)
    (hm : 0 < m) (hn : m < N) (X : Polygon N) :
    (incrementWeight m β X:ℂ) = (polygonRadius β:ℂ)^2 * separationSign (evenMark m) *
      ∑ i : Fin 3, (outgoingValue (N-m) (cartesian i) (cartesian i) (shiftPath N (N-m) X) -
        outgoingValue m (cartesian i) (cartesian i) X) := by
  have hz : cyclePolygon N X N = cyclePolygon N X 0 := by simp [cyclePolygon,show 0 < N by omega]
  have hs : (-1:ℂ)^(N-m) = (-1:ℂ)^m := by
    rw [← separationSign_eq,mark_sign he hn,separationSign_eq]
  have hd : (-1:ℂ)^m * (-1)^m = 1 := by
    rw [← mul_pow]
    simp
  simp only [incrementWeight,MarkEdge.increment,markEdge,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct,Complex.ofReal_sub,Complex.ofReal_sum,
    ← sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [outgoingValue,slowCoord,reroot_vertex hm hn,zero_add,Nat.one_add,
    Nat.sub_add_cancel hn.le,hz,separationSign_eq,hs,pow_zero,pow_one,coordFun,
    ContinuousMap.coe_mk,cartesian,axis_inner,PiLp.smul_apply,smul_eq_mul]
  push_cast
  linear_combination ((polygonRadius β:ℂ)^2 *
    ((cyclePolygon N X 1).val i * (cyclePolygon N X m).val i -
      (cyclePolygon N X 0).val i * (cyclePolygon N X (m+1)).val i)) * -hd

private theorem reroot_integral {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (h6 : 6 ≤ N) (hm : 0 < m) (hn : m < N) (e f : Point) :
    (∫ X, outgoingValue (N-m) e f (shiftPath N (N-m) X) * vertexPhase N m a b north X
      ∂closedPathMeasure β hb N h6) = outgoingIntegral (N-m) β b a e f hb h6 := by
  let F (X : Polygon N) := outgoingValue (N-m) e f X * vertexPhase N (N-m) b a north X
  have hF : Continuous F := by unfold F; fun_prop
  have hp := closedPathMeasure_cyclic β hb N h6 (N-m)
  have h := integral_map (μ := closedPathMeasure β hb N h6) hp.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  unfold F at h
  simp_rw [reroot_phase hm hn] at h
  exact h.symm


theorem increment_integral {N m : ℕ} (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (h6 : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) :
    let a := coupling N m β h
    let b := coupling N (N-m) β (-h)
    weightedVertex m β h north hb h6 (incrementWeight m β) =
      (polygonRadius β:ℂ)^2 * separationSign (evenMark m) *
        ∑ i : Fin 3, (outgoingIntegral (N-m) β b a (cartesian i) (cartesian i) hb h6 -
          outgoingIntegral m β a b (cartesian i) (cartesian i) hb h6) := by
  intro a b
  let μ := closedPathMeasure β hb N h6
  let V := vertexPhase N m a b north
  have hA (i : Fin 3) :
      Integrable (fun X => outgoingValue (N-m) (cartesian i) (cartesian i)
        (shiftPath N (N-m) X) * V X) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hB (i : Fin 3) :
      Integrable (fun X => outgoingValue m (cartesian i) (cartesian i) X * V X) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [weightedVertex,← vertexPhase_physical _ _ _ _ _ hn.le]
  simp_rw [incrementWeight_eq β he hm hn,mul_assoc ((polygonRadius β:ℂ)^2 * _),
    Finset.sum_mul,sub_mul]
  erw [integral_const_mul,integral_finsetSum _ (fun i _ => (hA i).sub (hB i))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  erw [integral_sub (hA i) (hB i),reroot_integral _ _ _ _ _ hm hn]
  rfl

/-- The physical radius tends to 1/2, and the change from physical
vertices to slow coordinates contributes the separation sign. -/
def incrementHeatTrace (even : Bool) (x ξ h : ℝ) : ℂ :=
  let a := h/(2*x)
  let b := -h/(2*(1-x))
  ((1/2:ℝ):ℂ)^2 * separationSign even *
    ∑ i : Fin 3, (outgoingHeatTrace even (1-x) ξ b a (cartesian i) (cartesian i) -
      outgoingHeatTrace even x ξ a b (cartesian i) (cartesian i))


theorem increment_limit
    {N m : ℕ → ℕ} {β h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}
    (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (h6 : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi-β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (N n:ℂ) * weightedVertex (m n) (β n) (h n) north (hb n) (h6 n)
      (incrementWeight (m n) (β n))) atTop (𝓝 (incrementHeatTrace even x ξ h₀)) := by
  have hi := marks_interior hN hx hy hm
  have hy' : 0 < 1-x := sub_pos.mpr hy
  have hm' := complement_fraction hN (hi.mono fun _ h => h.2.le) hm
  have hp' : ∀ᶠ n in atTop, evenMark ((N-m) n) = even := by
    filter_upwards [hi,hpar] with n hn hp
    exact (mark_sign (he n) hn.2).trans hp
  have hd := (arc_scaling hN hx hξ hm hs).1
  have h₁ := physical_field_limit hN hx hm hd hh
  have h₂ := physical_field_limit (m := N-m) hN hy' hm' hd hh.neg
  have ho := outgoing_limit hb h6 he hN hpar hx hy hξ hm hs h₁ h₂
  have hr := outgoing_limit (m := N-m) hb h6 he hN hp' hy' (by linarith) hξ hm' hs h₂ h₁
  have ht := (((physical_radius_limit hd).ofReal.pow 2).mul_const (separationSign even)).mul
    (tendsto_finsetSum univ fun i _ =>
      (hr (cartesian i) (cartesian i)).sub (ho (cartesian i) (cartesian i)))
  refine ht.congr' ?_
  filter_upwards [hi,hpar] with n hn hp
  rw [increment_integral _ _ _ _ (he n) hn.1 hn.2]
  dsimp only [Pi.sub_apply]
  rw [hp]
  simp_rw [← mul_sub,← Finset.mul_sum]
  ring

end Pendulum.Spherical
