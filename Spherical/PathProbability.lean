module

public import Spherical.PathMeasureEdges
public import Spherical.VertexMeasure

/-!
# Normalized law of the closed polygon

At every even length at least six the constant spherical harmonic alone
gives a mass of at least one. Normalization is therefore valid at finite
length. Under this probability law each vertex is uniformly distributed,
and either hairpin expectation is exactly its trace divided by the free
trace.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

section
variable (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) (he : Even N)

include he in
theorem closedPathMeasure_ge_one :
    1 ≤ (closedPathMeasure β hb N hn).real Set.univ := by
  have h := closedWalk_ge_one β hb N hn he
  rwa [← closedPathMeasure_mass β hb N hn, Complex.ofReal_re] at h

include he in
theorem closedPathMeasure_pos :
    0 < closedPathMeasure β hb N hn Set.univ :=
  (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le zero_lt_one
    (closedPathMeasure_ge_one β hb N hn he))).1

/-- Divide by the exact mass of the closed walks. -/
def closedPathProbability (_he : Even N) : Measure (Polygon N) :=
  (closedPathMeasure β hb N hn Set.univ)⁻¹ • closedPathMeasure β hb N hn

instance closedPathProbability_isProbability :
    IsProbabilityMeasure (closedPathProbability β hb N hn he) := by
  constructor
  rw [closedPathProbability, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (closedPathMeasure_pos β hb N hn he).ne' (measure_lt_top _ _).ne

theorem closedPathProbability_preserving (g : Frame) :
    MeasurePreserving (rotatePath N g) (closedPathProbability β hb N hn he)
      (closedPathProbability β hb N hn he) :=
  (closedPathMeasure_preserving β hb N hn g).smul_measure _

theorem closedPathProbability_cyclic (k : ℕ) :
    MeasurePreserving (shiftPath N k) (closedPathProbability β hb N hn he)
      (closedPathProbability β hb N hn he) :=
  (closedPathMeasure_cyclic β hb N hn k).smul_measure _

theorem closedPathProbability_marginal (i : Fin N) :
    (closedPathProbability β hb N hn he).map (fun X => X i) = uniform := by
  rw [rotation_marginal _ (closedPathProbability_preserving β hb N hn he) i,
    measure_univ, one_smul]

theorem closedPathProbability_edges :
    ∀ᵐ X ∂closedPathProbability β hb N hn he, ∀ i j : Fin N, j.val = (i.val + 1) % N →
      ⟪(X i).val, (X j).val⟫ = Real.cos β :=
  Measure.smul_absolutelyContinuous.ae_le (closedPathMeasure_edges β hb N hn)

theorem closedPathProbability_integral (F : Polygon N → ℂ) :
    (∫ X, F X ∂closedPathProbability β hb N hn he) =
      (∫ X, F X ∂closedPathMeasure β hb N hn) / closedWalk β (List.replicate N (Weight.ofC 1)) := by
  rw [closedPathProbability, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul,
    ← closedPathMeasure_mass β hb N hn, Measure.real_def, Complex.ofReal_inv, div_eq_inv_mul]

theorem closedPathProbability_limit (F : C(Polygon N,ℂ)) :
    Tendsto (fun s => regularPath β N s F / regularPath β N s 1) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ X, F X ∂closedPathProbability β hb N hn he)) := by
  rw [closedPathProbability_integral]
  apply (closedPathMeasure_limit β hb N hn F).div (regularPath_mass β hb N hn)
  rw [← closedPathMeasure_mass β hb N hn, Complex.ofReal_ne_zero]
  exact (lt_of_lt_of_le zero_lt_one (closedPathMeasure_ge_one β hb N hn he)).ne'

end

theorem vertexObservable_probability (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, vertexObservable N m β h e X ∂closedPathProbability β hb N hs he) =
      vertexWalk N m β h / vertexWalk N m β 0 := by
  rw [closedPathProbability_integral, vertexObservable_integral N m β h e hb hs hm hn,
    vertexWalk_zero _ _ _ hm hn]

theorem midpointObservable_probability (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, midpointObservable N m β h e X ∂closedPathProbability β hb N hs he) =
      midpointWalk N m β h / midpointWalk N m β 0 := by
  rw [closedPathProbability_integral, midpointObservable_integral N m β h e hb hs hm hn,
    midpointWalk_zero _ _ _ hm hn]

end Pendulum.Spherical
