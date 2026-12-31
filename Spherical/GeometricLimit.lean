module

public import Spherical.Geometric
public import Spherical.Uniform

/-!
# From closed spherical polygons to the quantum pendulum

The physical angle is π − δ. The finite observables in both limit
theorems use the heat-regularized return integral of the geometric walk.
No operator estimates or identifications are hypotheses.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

private theorem interior_marks (N m : ℕ) (hN : 6 ≤ N) {δ h : ℝ}
    (hmem : ((m:ℝ) / N, Real.sqrt N * δ, h) ∈ bulk) :
    0 < m ∧ m < N ∧ 0 < δ := by
  obtain ⟨hm,hn,hδ⟩ := hmem
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h₁ : (0:ℝ) < m := by simpa using (lt_div_iff₀ hp).mp hm
  have h₂ : (m:ℝ) < N := by simpa using (div_lt_iff₀ hp).mp hn
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂,
    pos_of_mul_pos_right hδ (Real.sqrt_nonneg _)⟩

/-- The finite numerator, mass and normalized observable at physical angle β. -/
def walkValues (N m : ℕ) (β h : ℝ) : ℂ × ℂ × ℂ :=
  let A := midpointWalk N m β h
  let B := midpointWalk N m β 0
  (A, B, A/B)

theorem walkValues_eq (N m : ℕ) (δ h : ℝ) (he : Even N) (hs : 6 ≤ N)
    (hm : 0 < m) (hn : m < N) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    walkValues N m (Real.pi-δ) h = traceValues N m δ h := by
  have hA := midpointWalk_trace (fun _ => N) (fun _ => m) (fun _ => δ) (fun _ => h)
    0 he hs hm hn hd
  have hB := midpointWalk_trace (fun _ => N) (fun _ => m) (fun _ => δ) 0
    0 he hs hm hn hd
  rw [sphericalTrace_zero _ _ _ _ he hn.le] at hB
  change midpointWalk N m (Real.pi-δ) 0 = _ at hB
  unfold walkValues traceValues
  rw [hA, hB]

/-- The two-arc limit with endpoint closure performed at each finite N. -/
theorem geometric_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => midpointWalk (N n) (m n) (Real.pi-δ n) (h n)) atTop
      (𝓝 (heatTrace calculus rotor x ξ h₀)) ∧
    Tendsto (fun n => midpointWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (heatTrace calculus rotor x ξ 0)) ∧
    (∀ᶠ n in atTop, midpointWalk (N n) (m n) (Real.pi-δ n) 0 ≠ 0) ∧
    Tendsto (fun n => midpointWalk (N n) (m n) (Real.pi-δ n) (h n) /
      midpointWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (heatTrace calculus rotor x ξ h₀ / heatTrace calculus rotor x ξ 0)) := by
  have hd := (arc_scaling hN hx hξ hm hs).1
  have ev : ∀ᶠ n in atTop, m n ≤ N n ∧
      sphericalTrace N m δ h n = midpointWalk (N n) (m n) (Real.pi-δ n) (h n) ∧
      freeTrace calculus N m (fun i => step (δ i)) n =
        midpointWalk (N n) (m n) (Real.pi-δ n) 0 := by
    filter_upwards [hN.eventually (eventually_ge_atTop 6), he, hm.eventually (lt_mem_nhds hx),
      hm.eventually (gt_mem_nhds hy), hs.eventually (lt_mem_nhds hξ),
      hd.eventually (gt_mem_nhds (show 0 < Real.pi/4 by positivity))]
        with n h6 hev h1 h2 h3 h4
    obtain ⟨ha,hb,hc⟩ := interior_marks (N n) (m n) h6 (δ := δ n) (h := h n) ⟨h1,h2,h3⟩
    have hu : δ n ≤ Real.pi/4 := le_of_lt h4
    refine ⟨hb.le, (midpointWalk_trace N m δ h n hev h6 ha hb ⟨hc,hu⟩).symm, ?_⟩
    rw [← sphericalTrace_zero N m δ n hev hb.le]
    exact (midpointWalk_trace N m δ 0 n hev h6 ha hb ⟨hc,hu⟩).symm
  obtain ⟨a,b,c,d⟩ := continuum_limit hN he (ev.mono fun _ hn => hn.1) hx hy hξ hm hs hh
  exact ⟨a.congr' (ev.mono fun _ hn => hn.2.1), b.congr' (ev.mono fun _ hn => hn.2.2),
    (ev.and c).mono fun _ hn => hn.1.2.2 ▸ hn.2,
    d.congr' (ev.mono fun _ hn => congrArg₂ (· / ·) hn.2.1 hn.2.2)⟩

/-- A single threshold works for every admissible walk in a compact set. -/
theorem geometric_uniform (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N → Even N → ∀ m : ℕ, ∀ δ h : ℝ,
      ((m:ℝ) / N, Real.sqrt N * δ, h) ∈ K →
      (walkValues N m (Real.pi-δ) h).2.1 ≠ 0 ∧
        dist (walkValues N m (Real.pi-δ) h)
          (traceLimits ((m:ℝ) / N, Real.sqrt N * δ, h)) < ε := by
  obtain ⟨k,hk'⟩ := continuum_uniform K hc hk hε
  obtain ⟨B,hB⟩ := hc.bddAbove_image (show ContinuousOn (fun p => p.2.1) K by fun_prop)
  have hu : Tendsto (fun n : ℕ => Real.sqrt n * (Real.pi / 4)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hu.eventually (eventually_ge_atTop B))
  refine ⟨max 6 (max k j), ?_⟩
  intro N hs he m δ h hp
  obtain ⟨ha,hb,hd⟩ := interior_marks N m (by omega) (hk hp)
  have hbnd : Real.sqrt N * δ ≤ B := hB ⟨_,hp,rfl⟩
  have hd' := le_of_mul_le_mul_left (hbnd.trans (hj N (by omega)))
    (Real.sqrt_pos.2 (show (0:ℝ) < N by exact_mod_cast (show 0 < N by omega)))
  rw [walkValues_eq N m δ h he (by omega) ha hb ⟨hd,hd'⟩]
  exact hk' N (by omega) he m hb.le δ h hp

end Pendulum.Spherical
