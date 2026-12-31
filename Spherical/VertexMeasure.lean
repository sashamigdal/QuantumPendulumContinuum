module

public import Spherical.VertexObservable
public import Spherical.PathMeasure
public import Spherical.Identification

/-!
# Integrating the two hairpins against the closed path measure

For either source the path measure gives the same integral as the
corresponding heat-regularized vertex product. The two exact finite
reductions differ by the endpoint phases at the marks.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

theorem vertexObservable_integral (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, vertexObservable N m β h e X ∂closedPathMeasure β hb N hs) = vertexWalk N m β h :=
  tendsto_nhds_unique (closedPathMeasure_limit β hb N hs _)
    (regularPath_vertex_limit N m β h e hb hs hm hn)

theorem midpointObservable_integral (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, midpointObservable N m β h e X ∂closedPathMeasure β hb N hs) = midpointWalk N m β h :=
  tendsto_nhds_unique (closedPathMeasure_limit β hb N hs _)
    (regularPath_midpoint_limit N m β h e hb hs hm hn)

/-- The vertex trace uses the phase at each mark. -/
theorem vertexObservable_trace (N m : ℕ) (β h : ℝ) (e : Point) (hb : 0 < β ∧ β < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, vertexObservable N m β h e X ∂closedPathMeasure β hb N hs) =
      vertexTrace N m (Real.pi-β) (coupling N m β h) (coupling N (N-m) β (-h)) := by
  rw [vertexObservable_integral N m β h e hb hs hm hn]
  have hd : 0 < Real.pi-β ∧ Real.pi-β < Real.pi := by constructor <;> linarith [hb.1,hb.2]
  simpa only [sub_sub_cancel] using vertexWalk_trace N m _ h hd he hs hm hn

/-- The midpoint trace has no extra endpoint phase. -/
theorem midpointObservable_trace (N m : ℕ) (β h : ℝ) (e : Point) (hb : 0 < β ∧ β < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    (∫ X, midpointObservable N m β h e X ∂closedPathMeasure β hb N hs) =
      pairedTrace N m (Real.pi-β) (coupling N m β h) (coupling N (N-m) β (-h)) := by
  rw [midpointObservable_integral N m β h e hb hs hm hn]
  have hd : 0 < Real.pi-β ∧ Real.pi-β < Real.pi := by constructor <;> linarith [hb.1,hb.2]
  simpa only [sub_sub_cancel] using midpointWalk_paired N m _ h hd he hs hm hn

end Pendulum.Spherical
