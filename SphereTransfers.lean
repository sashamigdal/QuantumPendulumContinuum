module

public import Sphere
public import Spherical.SharpPair
public import Spherical.BrownianLoop

/-!
# Transferring results between the two spherical walk proofs

The results here link the harmonic and geometric proofs. They are
checked separately from the eleven comparison targets.

The first section identifies the full spherical step at all interior angles
and proves the pointwise and norm bounds of S38.22 for the harmonic pair.
The second applies the bounded-generator construction and its local error
to the rotor defined by the Dyson series. The final section derives the
geometric midpoint limit using the harmonic convergence theorem and
identifies its limit with the free spherical loop expectation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Harmonic.Transfer
open Filter Topology MeasureTheory

/-- The coefficient definition works on the full open angular interval. -/
theorem step_full {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi) :
    step δ = Spherical.fullStep δ :=
  ofCoord_eq fun v i => by rw [Spherical.fullStep_apply δ hd, legendre_eq]

theorem step_average {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi) (f : Spherical.SphereL2) :
    ⇑(Spherical.fourier.symm (step δ (Spherical.fourier f))) =ᵐ[Spherical.uniform] fun x =>
      ∫ u : Circle, f (Spherical.neighbor x δ u) ∂Spherical.TangentFrame.direction := by
  rw [step_full hd]
  exact (Spherical.spherical_averaging δ hd f).1

/-- Equation S38.22 in harmonic coordinates. On the right the free pair
acts on the pointwise modulus of the original function on the sphere. -/
theorem pair_domination {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4)
    (b : ℝ) (f : Spherical.SphereL2) :
    ∀ᵐ x ∂Spherical.uniform,
      ‖Spherical.fourier.symm ((pair b δ - step δ ^ 2) (Spherical.fourier f)) x‖ ≤
        (|b| + b^2 / 2) * δ^2 *
          (Spherical.fourier.symm ((step δ ^ 2) (Spherical.fourier (Spherical.sphereModulus f))) x).re := by
  have e (g : Spherical.SphereL2) :
      Spherical.fourier.symm ((step δ ^ 2) (Spherical.fourier g)) = (Spherical.transport δ ^ 2) g := by
    apply Spherical.fourier.injective
    rw [Spherical.fourier.apply_symm_apply, step_full ⟨hd, by linarith⟩, sq, sq]
    change _ = Spherical.fourier (Spherical.transport δ (Spherical.transport δ g))
    rw [Spherical.fourier_transport, Spherical.fourier_transport]
    rfl
  rw [e, pair_eq_pair b hd hu, step_eq hd hu]
  exact Spherical.pair_domination hd hu b f

/-- The same comparison with the majorant given by iterated circle
averaging of the modulus of any representative. -/
theorem pair_domination_rep {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4)
    (b : ℝ) (f : Spherical.SphereL2) {g : Spherical.Point → ℂ}
    (hg : ⇑f =ᵐ[Spherical.uniform] g) :
    ∀ᵐ x ∂Spherical.uniform,
      ‖Spherical.fourier.symm ((pair b δ - step δ ^ 2) (Spherical.fourier f)) x‖ ≤
        (|b| + b^2 / 2) * δ^2 *
          (Spherical.avgFun δ (Spherical.avgFun δ (fun z => (‖g z‖ : ℂ))) x).re := by
  rw [pair_eq_pair b hd hu, step_eq hd hu]
  exact Spherical.pair_domination_rep hd hu b f hg

/-- The operator norm bound of S38.22 for the coefficient operators. -/
theorem pair_norm_sharp {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi / 4) (b : ℝ) :
    ‖pair b δ - step δ ^ 2‖ ≤ (|b| + b^2 / 2) * δ^2 := by
  rw [pair_eq_pair b hd hu, step_eq hd hu]
  exact Spherical.pair_norm_sharp hd hu b

/-- The same two-arc trace with the full step, including the odd join. -/
theorem trace_full (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (hd : 0 < δ n ∧ δ n < Real.pi) :
    walkTrace N m δ h n = Spherical.pairedTrace (N n) (m n) (δ n)
      (Spherical.coupling (N n) (m n) (Real.pi-δ n) (h n))
      (Spherical.coupling (N n) (N n-m n) (Real.pi-δ n) (-h n)) := by
  rw [Spherical.coupling_slow, Spherical.coupling_slow, walkTrace, trace2_eq_form]
  simp only [pair, phase_eq_phase, step_full hd, Spherical.pairedTrace, decide_eq_true_eq]
  rfl

theorem midpoint_full (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (he : Even (N n)) (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n)
    (hd : 0 < δ n ∧ δ n < Real.pi) :
    walkTrace N m δ h n = Spherical.midpointWalk (N n) (m n) (Real.pi - δ n) (h n) := by
  rw [Spherical.midpointWalk_paired _ _ _ _ hd he hs hm hn, trace_full N m δ h n hd]

/-- Closure of the open walk, for an arbitrary unit measuring axis. -/
theorem return_full (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) (e : Spherical.Point)
    (he : Even (N n)) (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n)
    (hd : 0 < δ n ∧ δ n < Real.pi) :
    Tendsto (fun s => Spherical.axisExpectation (N n) (m n) (Real.pi-δ n) (h n) s e)
      (𝓝[>] (0 : ℝ)) (𝓝 (walkTrace N m δ h n)) := by
  rw [trace_full N m δ h n hd]
  exact Spherical.axis_path_trace _ _ _ _ e hd he hs hm hn

/-- The cut exponentials converge strongly to the Dyson rotor. -/
theorem rotor_from_cuts (b s : ℝ) (hs : 0 ≤ s) (v : Modes) :
    Tendsto (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v)
      atTop (𝓝 (Spherical.rotor b s v)) := by
  rw [← heat_eq_rotor b hs]
  exact harmonic_model.2.2.2.2 b s hs v

/-- At fixed field the local defect on a heat orbit is fourth order in δ.
The explicit coefficient depends on the harmonic and the orbit time. -/
theorem rotor_defect {b B δ b₀ s : ℝ} (hb : |b| ≤ B) (hb₀ : |b₀| ≤ B)
    (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) (hs : 0 ≤ s) (i : ℕ) :
    ‖Spherical.pair δ b (Spherical.rotor b₀ s (Spherical.basis i)) -
      Spherical.rotor b₀ (s + 2 * δ ^ 2) (Spherical.basis i)‖ ≤
      Sphere.cLoc B b₀ * (δ ^ 2 * (δ ^ 2 + |b - b₀|)) *
        (Real.exp (Sphere.cV 2 b₀ * s) * Sphere.wt (Sphere.deg i) ^ 2) := by
  rw [Sphere.pair_eq_pairOp, ← Sphere.heat_eq_rotor b₀ hs,
      ← Sphere.heat_eq_rotor b₀ (show 0 ≤ s + 2 * δ ^ 2 by positivity)]
  exact Sphere.local_error hb hb₀ hδ hd hs i

/-- The norm in the convergence statement is applied to genuine
Hilbert–Schmidt differences from some index on. -/
theorem block_membership {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, HS (pair (b n) (δ n) ^ r n) ∧
      HS (pair (b n) (δ n) ^ r n - heat b₀ t) := by
  filter_upwards [hp, hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity),
    Spherical.block_hs ht hd hp hb clock] with n hn hu h
  rw [pair_eq_pair _ hn hu, heat_eq_rotor _ ht.le]
  exact h

/-- Grouping by degree also makes the lower bound explicit. -/
theorem free_mass {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatPair x ξ 0 = ((∑' l : ℕ, (2 * (l : ℝ) + 1) * Spherical.freeHeat (ξ^2) l : ℝ) : ℂ) ∧
      1 ≤ (heatPair x ξ 0).re := by
  rw [heatPair_eq_heatTrace _ _ hx.le hy.le]
  exact Spherical.normalization hx hy hξ

/-- The actual Dyson rotor and its trace calculus satisfy the original
Estimates structure, including the local error on every sampled column. -/
theorem rotor_estimates {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    Nonempty (Estimates Spherical.calculus Spherical.rotor
      (fun n => Spherical.pair (δ n) (b n)) (fun n => Spherical.step (δ n) ^ 2)
      r δ b t b₀) := by
  let D := Sphere.sphereEstimates
    (P := fun n => Spherical.pair (δ n) (b n)) (R := fun n => Spherical.step (δ n) ^ 2)
    (.of_forall fun n => Sphere.pair_eq_pairOp _ _) (.of_forall fun _ => rfl)
    ht hp hd hb clock
  refine ⟨⟨D.c, D.g, D.M, D.hc, D.hg, D.hM, D.pair, D.free, D.smoothing, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Sphere.heat_eq_rotor b₀ ht.le]
    exact D.heat
  · exact fun _ => Spherical.rotor_initial _ _
  · exact fun i => (Spherical.rotor_continuous b₀ _).continuousAt (Ici_mem_nhds ht)
  · intro i
    obtain ⟨C,hC,hE⟩ := D.localError i
    refine ⟨C,hC,?_⟩
    filter_upwards [hE] with n hn
    intro j hj
    rw [← Sphere.heat_eq_rotor b₀ (show 0 ≤ 2 * ((j:ℝ) * δ n ^ 2) by positivity),
        ← Sphere.heat_eq_rotor b₀ (show 0 ≤ 2 * (((j+1 : ℕ) : ℝ) * δ n ^ 2) by positivity)]
    exact hn j hj

/-- Derive the geometric limit from the harmonic proof and the finite
identifications only. The upper bound on m follows from its scaling. -/
theorem midpoint_limit_via_harmonics {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) (h n))
      atTop (𝓝 (heatPair x ξ h₀)) ∧
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) 0)
      atTop (𝓝 (heatPair x ξ 0)) ∧
    (∀ᶠ n in atTop, Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) 0 ≠ 0) ∧
    Tendsto (fun n => Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) (h n) /
      Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) := by
  have hd := (arc_scaling hN hx hξ hm hs).1
  have ev : ∀ᶠ n in atTop, m n ≤ N n ∧
      walkTrace N m δ h n = Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) (h n) ∧
      freeWalkTrace N m δ n = Spherical.midpointWalk (N n) (m n) (Real.pi-δ n) 0 := by
    filter_upwards [hN.eventually (eventually_ge_atTop 6), he, hm.eventually (lt_mem_nhds hx),
      hm.eventually (gt_mem_nhds hy), Sphere.step_eventually_pos hξ hs,
      hd.eventually_le_const (show (0 : ℝ) < Real.pi/4 by positivity)]
        with n h6 hev h1 h2 hp hu
    have hpos : (0:ℝ) < N n := by exact_mod_cast (show 0 < N n by omega)
    have ha : (0:ℝ) < m n := by simpa using (lt_div_iff₀ hpos).mp h1
    have hb : (m n:ℝ) < N n := by simpa using (div_lt_iff₀ hpos).mp h2
    have hm' : 0 < m n := by exact_mod_cast ha
    have hn : m n < N n := by exact_mod_cast hb
    have hg : 0 < δ n ∧ δ n < Real.pi := ⟨hp, by linarith⟩
    refine ⟨hn.le, midpoint_full _ _ _ _ n hev h6 hm' hn hg, ?_⟩
    rw [freeWalkTrace_eq_freeTrace _ _ _ _ hp hu,
        ← Spherical.sphericalTrace_zero N m δ n hev hn.le,
        ← walkTrace_eq_sphericalTrace N m δ 0 n hp hu]
    exact midpoint_full N m δ 0 n hev h6 hm' hn hg
  obtain ⟨a,b,c,d⟩ := sphere_limit hN he (ev.mono fun _ hn => hn.1) hx hy hξ hm hs hh
  exact ⟨a.congr' (ev.mono fun _ hn => hn.2.1), b.congr' (ev.mono fun _ hn => hn.2.2),
    (ev.and c).mono fun _ hn => hn.1.2.2 ▸ hn.2,
    d.congr' (ev.mono fun _ hn => congrArg₂ (· / ·) hn.2.1 hn.2.2)⟩

/-- Theorem 6.7(b) for the harmonic trace built from bounded cutoffs.
The same free loop works for all directions, fields and arc fractions. -/
theorem brownian_loop_formula {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (h : ℝ) (e : Spherical.Point) :
    heatPair x ξ h / heatPair x ξ 0 =
      Complex.ofReal (∫ ω, Spherical.axisLoopWeight e (Spherical.Loop.process (sq_pos_of_pos hξ))
        x ξ h ω ∂Spherical.Loop.law (sq_pos_of_pos hξ)) := by
  rw [heatPair_eq_heatTrace _ _ hx.le hy.le, heatPair_eq_heatTrace _ _ hx.le hy.le]
  exact (Spherical.brownian_loop_formula_axis hx hy hξ h e).2.2

end Pendulum.Harmonic.Transfer
