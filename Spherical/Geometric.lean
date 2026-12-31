module

public import Spherical.Midpoint
public import Spherical.PhaseFunction
public import Spherical.ClosedWalk

/-!
# Geometric midpoint walk and the exact two-arc formula

The physical angular step is β. Interior vertices contribute one full
field, and each of the two marks gets half of each neighboring field.
The argument of phaseFun is twice the exponent coefficient.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

def coupling (N m : ℕ) (β h : ℝ) : ℝ :=
  h * (N : ℝ) / (2 * Real.sin (β/2) * (m : ℝ))

def midpointWeights (N m : ℕ) (β h : ℝ) : List Weight :=
  (midpointFields N m (coupling N m β h) (coupling N (N-m) β (-h))).map
    (fun b => Weight.ofC (phaseFun b))

def midpointWalk (N m : ℕ) (β h : ℝ) : ℂ := closedWalk β (midpointWeights N m β h)

theorem midpointWeights_length (N m : ℕ) (β h : ℝ) (hm : 0 < m) (hn : m < N) :
    (midpointWeights N m β h).length = N := by
  rw [midpointWeights, List.length_map, midpointFields_length _ _ _ _ hm hn]

theorem coupling_slow (N m : ℕ) (δ h : ℝ) :
    coupling N m (Real.pi-δ) h = h * (N : ℝ) / (2 * Real.cos (δ/2) * (m : ℝ)) := by
  rw [coupling, sub_div, Real.sin_pi_div_two_sub]

theorem midpointWalk_trace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (he : Even (N n)) (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n)
    (hd : 0 < δ n ∧ δ n ≤ Real.pi/4) :
    midpointWalk (N n) (m n) (Real.pi-δ n) (h n) = sphericalTrace N m δ h n := by
  have hp : 0 < Real.pi-δ n ∧ Real.pi-δ n < Real.pi := by
    constructor <;> linarith [Real.pi_pos,hd.1,hd.2]
  rw [midpointWalk, closedWalk_trace _ hp _ (by rwa [midpointWeights_length _ _ _ _ hm hn]),
    walkMatrix, midpointWeights, List.map_map, coupling_slow, coupling_slow]
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase :=
    funext phase_matrix
  rw [e]
  exact midpoint_trace N m δ h n he hs hm hn hd

end Pendulum.Spherical
