module

public import Spherical.LoopRotation
public import Spherical.LoopFK
public import Spherical.GeometricLimit

/-!
# The free loop representation of the two-arc trace, Theorem 6.7(b)

The process is constructed at duration ξ² independently of x, h and the
choice of axis. Its finite-dimensional distributions use the heat kernel
of Δ/4 with the final transition back to the initial point.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- The free transition semigroup, extended by the identity at time zero,
has generator Δ/4 on every spherical harmonic, in the uniform norm. -/
theorem Loop.generator_mode (i : ℕ) :
    HasDerivWithinAt (fun t : ℝ => if t = 0 then mode i else q t (mode i))
      ((-(i.sqrt:ℂ) * (i.sqrt+1) / 4) • mode i) (Set.Ici 0) 0 := by
  have d : HasDerivAt (fun t => freeHeat t i.sqrt)
      (-(i.sqrt:ℝ) * (i.sqrt+1) / 4) 0 := by
    simpa [freeHeat] using
      (((((hasDerivAt_id' (0:ℝ)).neg).mul_const (i.sqrt:ℝ)).mul_const
        ((i.sqrt:ℝ)+1)).div_const 4).exp
  have dd := (d.ofReal_comp.smul_const (mode i)).hasDerivWithinAt (s := Set.Ici 0)
  push_cast at dd
  apply dd.congr
  · intro t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hp
    · simp [freeHeat]
    · rw [ite_eq_right hp.ne', q_mode hp]
  · simp [freeHeat]

/-- Two occupation integrals when the separation points north. -/
def loopWeight {A : Type*} (Y : ℝ → A → Point) (x ξ h : ℝ) (ω : A) : ℝ :=
  Real.exp (-(∫ s in (0:ℝ)..ξ^2*x, h^2/(64*x^2)*(1-height (Y s ω)^2))
    - (∫ s in ξ^2*x..ξ^2, h^2/(64*(1-x)^2)*(1-height (Y s ω)^2)))

/-- The paper's weight for a unit separation direction e. The squared
sine of the angle to e is one minus the squared scalar product. -/
def axisLoopWeight {A : Type*} (e : Point) (Y : ℝ → A → Point) (x ξ h : ℝ) (ω : A) : ℝ :=
  Real.exp (-(∫ s in (0:ℝ)..ξ^2*x, h^2/(64*x^2)*(1-⟪e.val,(Y s ω).val⟫^2))
    - (∫ s in ξ^2*x..ξ^2, h^2/(64*(1-x)^2)*(1-⟪e.val,(Y s ω).val⟫^2)))

/-- Any realization of the free loop gives the same answer. -/
theorem IsBrownianLoop.feynman_kac {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {x ξ : ℝ} {Y : ℝ → A → Point} (p : IsBrownianLoop μ (ξ^2) Y)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    Integrable (loopWeight Y x ξ h) μ ∧
    heatTrace calculus rotor x ξ h / heatTrace calculus rotor x ξ 0 =
      Complex.ofReal (∫ ω, loopWeight Y x ξ h ω ∂μ) := by
  let : IsProbabilityMeasure μ := p.probability
  exact ⟨Loop.grid_fk_integrable μ Y p.measurable p.continuous hx hy hξ h,
    Loop.grid_fk_paper μ Y p.measurable p.continuous p.trace hx hy hξ h⟩

/-- Theorem 6.7(b) for the constructed loop in polar coordinates. -/
theorem brownian_loop_formula {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) (h : ℝ) :
    let ht := sq_pos_of_pos hξ
    let Y := Loop.process ht
    let μ := Loop.law ht
    IsBrownianLoop μ (ξ^2) Y ∧ Integrable (loopWeight Y x ξ h) μ ∧
    heatTrace calculus rotor x ξ h / heatTrace calculus rotor x ξ 0 =
      Complex.ofReal (∫ ω, loopWeight Y x ξ h ω ∂μ) := by
  have p := Loop.process_spec (sq_pos_of_pos hξ)
  exact ⟨p, p.feynman_kac hx hy hξ h⟩

/-- Theorem 6.7(b) for every separation direction on the same probability space. -/
theorem brownian_loop_formula_axis {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (h : ℝ) (e : Point) :
    let ht := sq_pos_of_pos hξ
    let Y := Loop.process ht
    let μ := Loop.law ht
    IsBrownianLoop μ (ξ^2) Y ∧ Integrable (axisLoopWeight e Y x ξ h) μ ∧
    heatTrace calculus rotor x ξ h / heatTrace calculus rotor x ξ 0 =
      Complex.ofReal (∫ ω, axisLoopWeight e Y x ξ h ω ∂μ) := by
  intro ht Y μ
  have p := Loop.process_spec ht
  have eq : axisLoopWeight e Y x ξ h = loopWeight (fun s w => act (swapFrame e north)
      (Y s w)) x ξ h := by
    funext w
    simp only [axisLoopWeight, loopWeight, height_rotate]
  rw [eq]
  exact ⟨p, (p.rotate (swapFrame e north)).feynman_kac hx hy hξ h⟩

/-- Polar angle to a unit separation direction in Euclidean three-space. -/
def separationAngle (e n : Point) : ℝ := Real.arccos ⟪e.val,n.val⟫

theorem sin_sq_separationAngle (e n : Point) :
    Real.sin (separationAngle e n)^2 = 1 - ⟪e.val,n.val⟫^2 := by
  have h := abs_real_inner_le_norm e.val n.val
  rw [point_norm, point_norm, one_mul, abs_le] at h
  rw [separationAngle, Real.sin_sq, Real.cos_arccos h.1 h.2]

/-- The trace identity with the two sine-squared potentials written as in
Theorem 6.7(b). The free transition generator is given by Loop.generator_mode. -/
theorem brownian_loop_sin_sq {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (h : ℝ) (e : Point) :
    let ht := sq_pos_of_pos hξ
    let Y := Loop.process ht
    let V := fun (L : ℝ) (n : Point) => h^2/(64*L^2) * Real.sin (separationAngle e n)^2
    heatTrace calculus rotor x ξ h / heatTrace calculus rotor x ξ 0 =
      Complex.ofReal (∫ ω, Real.exp (-(∫ s in (0:ℝ)..ξ^2*x, V x (Y s ω))
        - (∫ s in ξ^2*x..ξ^2, V (1-x) (Y s ω))) ∂Loop.law ht) := by
  intro ht Y V
  simp only [V, sin_sq_separationAngle]
  exact (brownian_loop_formula_axis hx hy hξ h e).2.2

/-- The finite midpoint observable converges directly to the loop expectation. -/
theorem midpoint_brownian_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) (e : Point) :
    Tendsto (fun n => midpointWalk (N n) (m n) (Real.pi-δ n) (h n) /
      midpointWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (Complex.ofReal (∫ ω, axisLoopWeight e (Loop.process (sq_pos_of_pos hξ)) x ξ h₀ ω
        ∂Loop.law (sq_pos_of_pos hξ)))) := by
  rw [← (brownian_loop_formula_axis hx hy hξ h₀ e).2.2]
  exact (geometric_limit hN he hx hy hξ hm hs hh).2.2.2

end Pendulum.Spherical
