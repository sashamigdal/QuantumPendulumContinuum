module

public import Spherical.GeometricLimit
public import Spherical.WalkMass
public import Spherical.Axis
public import Spherical.SphereTrace

/-!
# Geometric return integrals and spherical traces

First close at fixed N, using the physical angle β. For the two-arc
formula δ = π − β is the angle between consecutive slow directions.
The mixed pair is retained whenever the separation is odd.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory
open scoped InnerProductSpace

/-- The two harmonic matrices for the polar coordinate and the field
act by the stated pointwise functions on all L² representatives. -/
theorem spherical_multiplication (b : ℝ) (f : SphereL2) :
    (⇑(fourier.symm (latitude (fourier f))) =ᵐ[uniform] fun x => (height x : ℂ) * f x) ∧
    (⇑(fourier.symm (phase b (fourier f))) =ᵐ[uniform] fun x =>
      Complex.exp (scale b * height x) * f x) := by
  rw [← latitude_matrix, ← phase_matrix, Weight.matrix_apply, Weight.matrix_apply,
    fourier.symm_apply_apply, fourier.symm_apply_apply]
  refine ⟨(Weight.ofC Zfun).multiplier_ae f, ?_⟩
  simp_rw [← phaseFun_apply]
  exact (Weight.ofC (phaseFun b)).multiplier_ae f

/-- The ordered product is trace class. Its trace in every Hilbert basis
is the return limit of the weighted open path expectation. -/
theorem closed_walk_identification (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    TraceClass (walkMatrix β L) ∧
    ∀ b : HilbertBasis ℕ ℂ SphereL2,
      Summable (fun i => ⟪b i, walkOperator β L (b i)⟫_ℂ) ∧
      Tendsto (fun s => pathExpectation β L.length
        (fun X => vertexProduct L X 0 * returnKernel s (X 0, X L.length)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, ⟪b i, walkOperator β L (b i)⟫_ℂ)) := by
  refine ⟨walkMatrix_class β hb L hn, fun b => ⟨(closedWalk_hasSum β hb L hn b).summable, ?_⟩⟩
  simp_rw [← walkIntegral_path]
  exact closedWalk_trace_L2 β hb L hn b

/-- Exact finite midpoint reduction, for the entire open angular interval. -/
theorem midpointWalk_paired (N m : ℕ) (δ h : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    midpointWalk N m (Real.pi-δ) h =
      pairedTrace N m δ (coupling N m (Real.pi-δ) h) (coupling N (N-m) (Real.pi-δ) (-h)) := by
  have hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]
  rw [midpointWalk, closedWalk_trace _ hp _ (by rwa [midpointWeights_length _ _ _ _ hm hn]),
    walkMatrix, midpointWeights, List.map_map]
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase := funext phase_matrix
  rw [e, midpoint_trace_full _ _ _ _ _ he hs hm hn hd]

/-- The source here is the difference of the empirical means of the two
arcs of midpoints, projected onto the first axis. The last midpoint uses
the initial vertex, while the heat kernel uses the true open endpoint. -/
theorem midpoint_path_trace (N m : ℕ) (δ h : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (midpointExpectation N m (Real.pi-δ) h) (𝓝[>] (0 : ℝ))
      (𝓝 (pairedTrace N m δ (coupling N m (Real.pi-δ) h)
        (coupling N (N-m) (Real.pi-δ) (-h)))) := by
  rw [← midpointWalk_paired N m δ h hd he hs hm hn]
  exact midpointExpectation_limit N m _ h (by constructor <;> linarith [hd.1, hd.2]) hs hm hn

/-- The same return limit for any prescribed unit measuring direction. -/
theorem axis_path_trace (N m : ℕ) (δ h : ℝ) (e : Point) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (fun s => axisExpectation N m (Real.pi-δ) h s e) (𝓝[>] (0 : ℝ))
      (𝓝 (pairedTrace N m δ (coupling N m (Real.pi-δ) h)
        (coupling N (N-m) (Real.pi-δ) (-h)))) := by
  exact (midpoint_path_trace N m δ h hd he hs hm hn).congr'
    (eventually_mem_nhdsWithin.mono fun s hpos =>
      (midpointExpectation_axis N m _ h s e hpos).symm)

end Pendulum.Spherical
