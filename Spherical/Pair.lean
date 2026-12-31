module

public import Spherical.Step
public import Spherical.Smoothing
public import Continuum

/-!
# Hilbert–Schmidt estimates on a complete arc

The two phases can vary with the step angle. Neither commutation with the
walk nor a relation between the phases is needed for the smoothing bound.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- A pointwise estimate for each power of a gauged pair in harmonic coordinates. -/
theorem pair_smoothing (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
    {U V : Op} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) {j : ℕ} (hj : 4 ≤ j) :
    let P := (U * step δ * V) * (V * step δ * U)
    HS (P ^ j) ∧ hsNorm (P ^ j) ≤ 1 + 3 / (j * (gap * δ^2) / 7) :=
  (profile δ).tests_hs
    (pair_tests (profile_factor _ δ hδ hd (step_apply δ hδ hd)) hu hv j)
    (profile_partial δ hδ j hj)

def smoothingBound (t : ℝ) : ℝ := 1 + 3 / (gap * t / 56)

theorem smoothingBound_pos {t : ℝ} (ht : 0 < t) : 0 < smoothingBound t := by
  have := gap_pos
  unfold smoothingBound
  positivity

variable {δ : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}

/-- The smoothing field of Estimates, uniformly on the longer half of the arc. -/
theorem arc_smoothing (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    {U V : ℕ → Op} (hu : ∀ᶠ n in atTop, ‖U n‖ ≤ 1) (hv : ∀ᶠ n in atTop, ‖V n‖ ≤ 1) :
    ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
      HS (gaugedPair (fun i => step (δ i)) U V n ^ j) ∧
      hsNorm (gaugedPair (fun i => step (δ i)) U V n ^ j) ≤ smoothingBound t := by
  have hg := gap_pos
  filter_upwards [hδ, hd.eventually_le_const (by positivity : 0 < Real.pi / 4),
    (pairs_grow ht hd clock).eventually (eventually_ge_atTop 8),
    clock.eventually_const_le (by linarith : t/2 < t), hu, hv] with n hn hp hr hl h₁ h₂
  intro j hj
  have h := pair_smoothing (δ n) hn hp h₁ h₂ (show 4 ≤ j by omega)
  refine ⟨h.1, h.2.trans ?_⟩
  have hrj : (r n:ℝ) ≤ 2 * (j:ℝ) := by exact_mod_cast hj
  have ha : gap * t / 56 ≤ j * (gap * δ n ^ 2) / 7 := by
    have hh : t ≤ 8 * j * δ n ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hrj (sq_nonneg (δ n))]
    linarith [mul_le_mul_of_nonneg_left hh hg.le]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) ha)

theorem free_smoothing (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
      HS (freePair (fun i => step (δ i)) n ^ j) ∧
      hsNorm (freePair (fun i => step (δ i)) n ^ j) ≤ smoothingBound t := by
  have hu : ∀ᶠ _ : ℕ in atTop, ‖(1 : Op)‖ ≤ 1 := Eventually.of_forall fun _ => norm_one.le
  simpa [gaugedPair, freePair, sq] using arc_smoothing ht hd hδ clock hu hu

end Pendulum.Spherical
