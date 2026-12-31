module

public import Spherical.MeanSource
public import Spherical.PathMeasureEdges
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The two contact terms on a spherical polygon

The formula starts with the cross products in (S8.7), in rescaled
units with the common factor ν² omitted. Pairing the two contacts
cancels both half-site corrections against the change from vertices
to midpoints. The remaining terms of order 1/N are kept exactly.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace Matrix

/-- An outgoing edge, with positions in physical units. -/
structure MarkEdge where
  start : Space
  stop : Space

def markEdge {N : ℕ} (β : ℝ) (X : Polygon N) (k : ℕ) : MarkEdge :=
  ⟨polygonRadius β • (cyclePolygon N X k).val,
    polygonRadius β • (cyclePolygon N X (k+1)).val⟩

def polygonMean {N : ℕ} (β : ℝ) (X : Polygon N) : Space :=
  (N:ℝ)⁻¹ • ∑ i, polygonRadius β • (X i).val

theorem polygonMean_axis {N : ℕ} (β : ℝ) (e : Point) (X : Polygon N) :
    ⟪e.val, polygonMean β X⟫ = axisMean N β e X := by
  simp only [polygonMean, real_inner_smul_right, inner_sum, axisMean, div_eq_inv_mul]

namespace MarkEdge

def jump (u : MarkEdge) := u.stop - u.start

def mid (u : MarkEdge) := (1/2:ℝ) • (u.start + u.stop)

def centered (u : MarkEdge) (A : Space) := u.mid - A

def curl (u : MarkEdge) (A : Space) : Fin 3 → ℝ :=
  (u.centered A).ofLp ⨯₃ u.jump.ofLp

/-- Orthogonal projection onto the plane normal to a unit jump. -/
def project (u : MarkEdge) (v : Space) := v - ⟪u.jump,v⟫ • u.jump

def regular (u : MarkEdge) : Prop := ‖u.jump‖ = 1 ∧ ⟪u.jump,u.mid⟫ = 0

/-- The oriented contact. The argument κ is 1/2 minus the arc fraction,
before the half-site correction of (S8.7). -/
def contact (u v : MarkEdge) (A : Space) (N : ℕ) (κ : ℝ) : ℝ :=
  -((v.jump.ofLp ⨯₃ ((κ - 1/(2*(N:ℝ))) • u.jump -
    (N:ℝ)⁻¹ • (u.start - A)).ofLp) ⬝ᵥ v.curl A)

def weight (u v : MarkEdge) (A : Space) (N : ℕ) (κ : ℝ) : ℝ :=
  -(u.curl A ⬝ᵥ v.curl A) + (u.contact v A N κ + v.contact u A N (-κ))/2

private theorem dot (v w : Space) : v.ofLp ⬝ᵥ w.ofLp = ⟪v,w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem curl_dot (u v : MarkEdge) (A : Space) :
    u.curl A ⬝ᵥ v.curl A =
      ⟪u.centered A,v.centered A⟫ * ⟪u.jump,v.jump⟫ -
      ⟪u.centered A,v.jump⟫ * ⟪u.jump,v.centered A⟫ := by
  simp only [curl, cross_dot_cross, dot]

private theorem center_correction (u : MarkEdge) (A : Space) (N : ℕ) (κ : ℝ) :
    (κ - 1/(2*(N:ℝ))) • u.jump - (N:ℝ)⁻¹ • (u.start-A) =
      κ • u.jump - (N:ℝ)⁻¹ • u.centered A := by
  simp only [centered, mid, jump, div_eq_mul_inv, mul_inv_rev]
  module

theorem contact_project (u v : MarkEdge) (A : Space) (N : ℕ) (κ : ℝ) (hv : v.regular) :
    u.contact v A N κ =
      ⟪κ • u.jump - (N:ℝ)⁻¹ • u.centered A, v.mid - v.project A⟫ := by
  rw [contact, center_correction, curl, cross_dot_cross, dot, dot, dot, dot,
    real_inner_self_eq_norm_sq, hv.1, centered, inner_sub_right v.jump, hv.2,
    project, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right]
  ring

/-- The cancellation of the two products of midpoints. -/
theorem jump_mid (u v : MarkEdge) :
    ⟪u.jump,v.mid⟫ - ⟪v.jump,u.mid⟫ =
      ⟪u.stop,v.start⟫ - ⟪u.start,v.stop⟫ := by
  simp only [jump, mid, real_inner_smul_right, inner_add_right, inner_sub_left]
  rw [real_inner_comm u.start v.stop, real_inner_comm u.stop v.start,
    real_inner_comm u.stop v.stop, real_inner_comm u.start v.start]
  ring

/-- The single-increment terms in physical coordinates. -/
def increment (u v : MarkEdge) := ⟪u.stop,v.start⟫ - ⟪u.start,v.stop⟫

/-- The part linear in the mean, without any replacement of jumps by
their limiting radial directions. -/
def meanTerm (u v : MarkEdge) (A : Space) :=
  (1 + ⟪u.jump,v.jump⟫) * ⟪v.jump - u.jump,A⟫

def correction (u v : MarkEdge) (A : Space) (N : ℕ) :=
  (⟪u.centered A,v.mid - v.project A⟫ + ⟪v.centered A,u.mid - u.project A⟫) / (2*N)

theorem weight_exact (u v : MarkEdge) (A : Space) (N : ℕ) (κ : ℝ)
    (hu : u.regular) (hv : v.regular) :
    u.weight v A N κ = κ/2 * (u.increment v + u.meanTerm v A) -
      (u.curl A ⬝ᵥ v.curl A) - u.correction v A N := by
  rw [weight, contact_project _ _ _ _ _ hv, contact_project _ _ _ _ _ hu, increment, ← jump_mid,
    meanTerm, correction]
  simp only [project, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    div_eq_mul_inv, mul_inv_rev]
  rw [real_inner_comm u.jump v.jump]
  ring

/-- Exact equation for the reversed arc fraction, including the half site. -/
theorem reverse_coefficient {N m : ℕ} (hm : m ≤ N) (hN : 0 < N) :
    -(1/2 - (m:ℝ)/N) - 1/(2*(N:ℝ)) =
      1/2 - ((↑(N-m) : ℝ) + 1/2)/N := by
  rw [Nat.cast_sub hm]
  field_simp
  ring

end MarkEdge

theorem markEdge_regular {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) :
    ∀ᵐ X ∂closedPathMeasure β hb N hs, ∀ k : ℕ, (markEdge β X k).regular := by
  have hp : 0 < N := by omega
  filter_upwards [closedPathMeasure_unit_edges β hb N hs] with X hX
  intro k
  have he := hX ⟨k%N,Nat.mod_lt _ hp⟩ ⟨(k+1)%N,Nat.mod_lt _ hp⟩
    (by simp only [Nat.mod_add_mod])
  have hn : ‖(markEdge β X k).start‖ = ‖(markEdge β X k).stop‖ := by
    simp [markEdge,norm_smul]
  constructor
  · rw [MarkEdge.jump, norm_sub_rev]
    simpa only [markEdge, cyclePolygon, dite_eq_left (Nat.mod_lt _ hp)] using he
  · rw [MarkEdge.jump, MarkEdge.mid, real_inner_smul_right, inner_add_right, inner_sub_left,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn,
      real_inner_comm (markEdge β X k).start (markEdge β X k).stop]
    ring

/-- The physical pair of marks 0,m in (S8.7), with the true polygon mean. -/
def pairWeight {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) :=
  (markEdge β X 0).weight (markEdge β X m) (polygonMean β X) N (1/2 - (m:ℝ)/N)

theorem pairWeight_exact {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (m : ℕ) :
    ∀ᵐ X ∂closedPathMeasure β hb N hs,
      let u := markEdge β X 0
      let v := markEdge β X m
      let A := polygonMean β X
      pairWeight m β X = (1/2 - (m:ℝ)/N)/2 * (u.increment v + u.meanTerm v A) -
        (u.curl A ⬝ᵥ v.curl A) - u.correction v A N :=
  (markEdge_regular hb hs).mono fun _ hX =>
    MarkEdge.weight_exact _ _ _ _ _ (hX 0) (hX m)

@[fun_prop] theorem polygonMean_continuous (N : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => polygonMean β X) := by
  unfold polygonMean
  fun_prop

@[fun_prop] theorem pairWeight_continuous (N m : ℕ) (β : ℝ) :
    Continuous (fun X : Polygon N => pairWeight m β X) := by
  simp only [pairWeight, MarkEdge.weight, MarkEdge.contact, MarkEdge.curl,
    cross_dot_cross, MarkEdge.dot, MarkEdge.centered, MarkEdge.mid, MarkEdge.jump, markEdge]
  fun_prop

end Pendulum.Spherical
