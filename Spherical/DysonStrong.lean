module

public import Spherical.DysonMesh
public import Spherical.Riemann
public import Spherical.Evolution

/-!
# Strong convergence for a bounded defect of the free pair

On every fixed Dyson order, discrete first-defect sums converge to time
integrals. The factorial bound then removes the truncation. The argument
uses strong convergence of the scaled defects, without any commutation
between a defect and the free evolution.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset Filter Topology

variable {δ : ℕ → ℝ} {P D : ℕ → Op} {V : Op} {C : ℝ}
  {r : ℕ → ℕ} {t : ℝ}

private theorem moving_free (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => ((step (δ n)^2)^r n) (x n)) atTop (𝓝 (heatOp t v)) :=
  moving_input (F := fun n => ((step (δ n)^2)^r n))
    (Eventually.of_forall fun _ => power_bound (power_bound (step_norm _) _) _)
    (step_heat_strong ht hd hp clock) hx

/-- Convergence at every fixed truncation order, allowing the initial
vector and the discrete length of the arc to vary. -/
theorem discrete_limit (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) (m : ℕ) :
    Tendsto (fun n => discrete (step (δ n)^2) (D n) (2 * (δ n)^2) (m+1) (r n) (x n))
      atTop (𝓝 (dysonTerm V m t v)) := by
  induction m generalizing t r x v with
  | zero =>
    simp only [Nat.zero_add, discrete_one, dysonTerm]
    exact moving_free ht hd hp clock hx
  | succ m ih =>
    let h := fun n => 2 * (δ n)^2
    let R := fun n => step (δ n)^2
    let f := fun u => dysonTerm V m (t-u) (V (heatOp u v))
    let g := fun n i => discrete (R n) (D n) (h n) (m+1) (r n-1-i) (D n ((R n ^ i) (x n)))
    have hh : Tendsto h atTop (𝓝 0) := by simpa [h] using (hd.pow 2).const_mul 2
    have hh' : ∀ᶠ n in atTop, 0 < h n := hp.mono fun n hn => by unfold h; positivity
    have hf : Continuous f := by
      exact (dysonTerm_continuous V m).comp
        ((continuous_const.sub continuous_id).prodMk (V.continuous.comp (heatOp_strong v)))
    have hb : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i : ℕ, i < r n → ‖g n i‖ ≤ B :=
      discrete_grid_bound (R := R) (h := h) hP (fun _ => power_bound (step_norm _) _)
        he (hh'.mono fun _ hn => hn.le) hD ht clock hx _
    have hi : Tendsto (fun n => h n • ∑ i ∈ range (r n), g n i)
        atTop (𝓝 (∫ u in 0..t, f u)) := by
      refine riemann_limit hh hh' clock ht f g hf.continuousOn hb ?_
      intro u hu i hir hi
      have hrest := clock_rest hh clock hi hir
      have hinput := moving_input hD hv (moving_free hu.1.le hd hp hi hx)
      exact ih (sub_nonneg.mpr hu.2.le) hrest hinput
    rw [dysonTerm]
    simp only [discrete.eq_2]
    exact (moving_free ht hd hp clock hx).add hi

/-- The continuous expansion evaluated by taking the limit over the number
of terms. The convergence theorem proves existence in the time scaling. -/
def dysonLimit (V : Op) (t : ℝ) (x : Modes) : Modes :=
  limUnder atTop (fun m => dysonTerm V m t x)

/-- The continuous Dyson expansion and discrete powers have a common limit. -/
theorem dyson_convergence (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    (x : Modes) :
    Tendsto (fun n => (P n ^ r n) x) atTop (𝓝 (dysonLimit V t x)) ∧
    Tendsto (fun m => dysonTerm V m t x) atTop (𝓝 (dysonLimit V t x)) := by
  let a := fun m : ℕ => ((t+1)*C)^(m+1) / (m+1).factorial * ‖x‖
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop ((t+1)*C)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [a, Function.comp_apply, zero_mul] using h.mul_const ‖x‖
  have hw := discrete_limit hd hp hP hD he hv ht clock (tendsto_const_nhds (x := x))
  have hu : ∀ m, ∀ᶠ n in atTop, dist ((P n ^ r n) x)
      (discrete (step (δ n)^2) (D n) (2 * (δ n)^2) (m+1) (r n) x) ≤ a m := by
    intro m
    filter_upwards [hP, hD, he, clock.eventually_le_const (by linarith : t < t + 1)]
      with n hn hdn hen hc
    rw [dist_eq_norm]
    exact discrete_tail hn (power_bound (step_norm _) _) hen (by positivity) hdn _ _ _ hc
  obtain ⟨y,hy,hv'⟩ := approximation_limit ha hw hu
  rw [dysonLimit, hv'.limUnder_eq]
  exact ⟨hy, hv'⟩

theorem dyson_strong (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    (x : Modes) :
    Tendsto (fun n => (P n ^ r n) x) atTop (𝓝 (dysonLimit V t x)) :=
  (dyson_convergence hd hp hP hD he hv ht clock x).1

end Pendulum.Spherical
