module

public import Spherical.IncrementLimit
public import Spherical.PathProbability

/-!
# Interchanging the two marks of the bulk observable

Starting the loop at the second mark exchanges the two midpoint
averages. Reversing the axis compensates for the sign change in their
difference. The closed path law is cyclic and the integrated observable
is independent of the axis.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset

private theorem midpoint_reroot {N m : ℕ} (hm : 0 < m) (hn : m < N)
    (β h : ℝ) (e : Point) (X : Polygon N) :
    midpointObservable N (N-m) β h e (shiftPath N (N-m) X) =
      midpointObservable N m β h (antipode e) X := by
  let Y := cyclePolygon N X
  let Z := cyclePolygon N (shiftPath N (N-m) X)
  have h₁ (j : ℕ) : Z j = Y (m+j) := by
    rw [Nat.add_comm]
    exact reroot_vertex hm hn j X
  have h₂ (j : ℕ) : Z (N-m+j) = Y j := by
    rw [h₁,← Nat.add_assoc,Nat.add_sub_of_le hn.le]
    simp [Y,cyclePolygon]
  have h₃ (j : ℕ) : axisMidpointHeight β e Z j = axisMidpointHeight β e Y (m+j) := by
    simp only [axisMidpointHeight,h₁,Nat.add_assoc]
  have h₄ (j : ℕ) : axisMidpointHeight β e Z (N-m+j) = axisMidpointHeight β e Y j := by
    simp only [axisMidpointHeight,Nat.add_assoc,h₂]
  have h₅ (j : ℕ) : axisMidpointHeight β (antipode e) Y j = -axisMidpointHeight β e Y j := by
    simp only [axisMidpointHeight,antipode_val,inner_neg_left]
    ring
  have hq : axisMidpointQ N (N-m) β e Z = axisMidpointQ N m β (antipode e) Y := by
    simp only [axisMidpointQ,Nat.sub_sub_self hn.le,h₄,h₃,h₅,sum_neg_distrib]
    ring
  simp only [midpointObservable,ContinuousMap.coe_mk]
  rw [hq]

theorem bulk_swap {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) (h : ℝ) (e : Point) :
    (∫ X, midpointObservable N (N-m) β h e X ∂closedPathProbability β hb N hs he) =
      (∫ X, midpointObservable N m β h e X ∂closedPathProbability β hb N hs he) := by
  have hp := closedPathProbability_cyclic β hb N hs he (N-m)
  have ht := integral_map (μ := closedPathProbability β hb N hs he) hp.measurable.aemeasurable
    (midpointObservable N (N-m) β h e).continuous.aestronglyMeasurable
  rw [hp.map_eq] at ht
  simp_rw [midpoint_reroot hm hn] at ht
  rw [ht,midpointObservable_probability N m β h (antipode e) hb he hs hm hn,
    midpointObservable_probability N m β h e hb he hs hm hn]

end Pendulum.Spherical
