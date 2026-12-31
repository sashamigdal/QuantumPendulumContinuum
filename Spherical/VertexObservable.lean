module

public import Spherical.VertexPath
public import Spherical.PathFunctional

/-!
# Hairpins on the space of N directions

Both observables are continuous functions on the same finite product.
The last midpoint wraps to the initial direction. Its physical position
never depends on the extra open endpoint used by the return kernel.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset

/-- Extend a nonempty tuple periodically to use the path formulas.
The empty tuple receives the constant north path. -/
def cyclePolygon (N : ℕ) (Y : Polygon N) (k : ℕ) : Point :=
  if hk : k % N < N then Y ⟨k % N,hk⟩ else north

@[fun_prop] theorem cyclePolygon_continuous (N : ℕ) : Continuous (cyclePolygon N) := by
  apply continuous_pi
  intro k
  unfold cyclePolygon
  split
  · exact continuous_apply _
  · exact continuous_const

theorem cyclePolygon_prefix (N : ℕ) (hN : 0 < N) (X : ℕ → Point) :
    cyclePolygon N (prefixPath N X) = closePath N X := by
  funext k
  simp [cyclePolygon, Nat.mod_lt k hN, prefixPath, closePath]

def vertexObservable (N m : ℕ) (β h : ℝ) (e : Point) : C(Polygon N,ℂ) :=
  ⟨fun Y => Complex.exp (Complex.I * ↑(h * N * axisVertexQ N m β e (cyclePolygon N Y))),
    by unfold axisVertexQ axisVertexHeight; fun_prop⟩

def midpointObservable (N m : ℕ) (β h : ℝ) (e : Point) : C(Polygon N,ℂ) :=
  ⟨fun Y => Complex.exp (Complex.I * ↑(h * N * axisMidpointQ N m β e (cyclePolygon N Y))),
    by unfold axisMidpointQ axisMidpointHeight; fun_prop⟩

private theorem axisVertexQ_close (N m : ℕ) (β : ℝ) (e : Point) (X : ℕ → Point)
    (hm : m ≤ N) : axisVertexQ N m β e (closePath N X) = axisVertexQ N m β e X := by
  have hx (k : ℕ) (hk : k < N) :
      axisVertexHeight β e (closePath N X) k = axisVertexHeight β e X k := by
    rw [axisVertexHeight, closePath, Nat.mod_eq_of_lt hk]
    rfl
  unfold axisVertexQ
  congr 2
  · apply sum_congr rfl
    exact fun k hk => hx k (lt_of_lt_of_le (mem_range.mp hk) hm)
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    exact hx _ (by omega)

theorem regularPath_vertex (N m : ℕ) (β h s : ℝ) (e : Point) (hN : 0 < N) (hm : m ≤ N) :
    regularPath β N s (vertexObservable N m β h e) = axisVertexExpectation N m β h s e := by
  rw [regularPath_apply, axisVertexExpectation]
  congr 1
  funext X
  simp only [vertexObservable, ContinuousMap.coe_mk, cyclePolygon_prefix N hN,
    axisVertexQ_close N m β e X hm]

theorem regularPath_midpoint (N m : ℕ) (β h s : ℝ) (e : Point) (hN : 0 < N) :
    regularPath β N s (midpointObservable N m β h e) = axisExpectation N m β h s e := by
  rw [regularPath_apply, axisExpectation]
  congr 1
  funext X
  simp only [midpointObservable, ContinuousMap.coe_mk, cyclePolygon_prefix N hN]

theorem regularPath_vertex_limit (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (fun s => regularPath β N s (vertexObservable N m β h e))
      (𝓝[>] (0:ℝ)) (𝓝 (vertexWalk N m β h)) := by
  simp_rw [regularPath_vertex N m β h _ e (by omega) hn.le]
  exact axisVertexExpectation_limit N m β h e hb hs hm hn

theorem regularPath_midpoint_limit (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (fun s => regularPath β N s (midpointObservable N m β h e))
      (𝓝[>] (0:ℝ)) (𝓝 (midpointWalk N m β h)) := by
  simp_rw [regularPath_midpoint N m β h _ e (by omega)]
  exact (midpointExpectation_limit N m _ h hb hs hm hn).congr'
    (eventually_mem_nhdsWithin.mono fun s hpos => (midpointExpectation_axis N m _ h s e hpos).symm)

end Pendulum.Spherical
