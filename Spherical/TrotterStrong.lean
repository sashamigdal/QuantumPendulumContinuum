module

public import Spherical.TrotterStep

/-!
# Strong convergence of the sampled potential

The free evolution on each subinterval is exact. Iterating on a mesh
gives successive Riemann sums for the continuous Dyson expansion, with
a factorial bound on their tails independent of the mesh.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset Filter Topology

theorem freeHeat_pow (s : ℝ) (l j : ℕ) : freeHeat s l ^ j = freeHeat (j*s) l := by
  rw [freeHeat, freeHeat, ← Real.exp_natCast_mul]
  ring_nf

theorem heat_power {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : heatOp s ^ j = heatOp (j*s) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact ContinuousLinearMap.ext fun x => (heatOp_initial_eq x).symm
  | succ j ih =>
    rw [pow_succ, ih]
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext i
    change heatOp (j*s) (heatOp s v) i = _
    rw [heatOp_apply (by positivity), heatOp_apply hs, heatOp_apply (by positivity),
      ← mul_assoc, ← Complex.ofReal_mul, ← freeHeat_pow s i.sqrt j,
      ← freeHeat_pow s i.sqrt (j+1), pow_succ]

variable {s : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}

private theorem moving_heat (hp : ∀ᶠ n in atTop, 0 < s n)
    (clock : Tendsto (fun n => (r n : ℝ) * s n) atTop (𝓝 t))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => (heatOp (s n)^r n) (x n)) atTop (𝓝 (heatOp t v)) := by
  refine (heatOp_joint.continuousAt.tendsto.comp (clock.prodMk_nhds hx)).congr' ?_
  filter_upwards [hp] with n hn
  rw [heat_power hn.le]
  rfl

private theorem trotter_discrete (b : ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < s n)
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * s n) atTop (𝓝 t))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) (m : ℕ) :
    Tendsto (fun n => discrete (heatOp (s n)) (heatDefect b (s n)) (s n) (m+1) (r n) (x n))
      atTop (𝓝 (dysonTerm (potential b) m t v)) := by
  induction m generalizing t r x v with
  | zero =>
    simp only [Nat.zero_add, discrete_one, dysonTerm]
    exact moving_heat hp clock hx
  | succ m ih =>
    let R := fun n => heatOp (s n)
    let D := fun n => heatDefect b (s n)
    let V := potential b
    let f := fun u => dysonTerm V m (t-u) (V (heatOp u v))
    let g := fun n i => discrete (R n) (D n) (s n) (m+1) (r n-1-i) (D n ((R n ^ i) (x n)))
    have h := heatDefect_strong b hs hp
    obtain ⟨C,hC⟩ := h.bound
    have hf : Continuous f := by
      exact (dysonTerm_continuous V m).comp
        ((continuous_const.sub continuous_id).prodMk (V.continuous.comp (heatOp_strong v)))
    have hb : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i : ℕ, i < r n → ‖g n i‖ ≤ B :=
      discrete_grid_bound (P := fun n => pairHeat b (s n)) (R := R) (h := s)
        (hp.mono fun _ hn => pairHeat_norm b hn.le) (fun _ => heatOp_norm _)
        (hp.mono fun _ hn => heat_decompose b hn) (hp.mono fun _ hn => hn.le)
        hC ht clock hx _
    have hi : Tendsto (fun n => s n • ∑ i ∈ range (r n), g n i)
        atTop (𝓝 (∫ u in 0..t, f u)) := by
      refine riemann_limit hs hp clock ht f g hf.continuousOn hb ?_
      intro u hu i hir hi
      have hrest := clock_rest hs clock hi hir
      have hinput := h.vary (moving_heat hp hi hx)
      exact ih (sub_nonneg.mpr hu.2.le) hrest hinput
    rw [dysonTerm]
    simp only [discrete.eq_2]
    exact (moving_heat hp clock hx).add hi

theorem trotter_strong (b : ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < s n) (ht : 0 ≤ t)
    (clock : Tendsto (fun n => (r n : ℝ) * s n) atTop (𝓝 t)) (x : Modes) :
    Tendsto (fun n => (pairHeat b (s n) ^ r n) x) atTop (𝓝 (rotor b t x)) := by
  obtain ⟨C,hC⟩ := (heatDefect_strong b hs hp).bound
  let a := fun m : ℕ => ((t+1)*C)^(m+1) / (m+1).factorial * ‖x‖
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop ((t+1)*C)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [a, Function.comp_apply, zero_mul] using h.mul_const ‖x‖
  have hw := trotter_discrete b hs hp ht clock (tendsto_const_nhds (x := x))
  have hu : ∀ m, ∀ᶠ n in atTop, dist ((pairHeat b (s n) ^ r n) x)
      (discrete (heatOp (s n)) (heatDefect b (s n)) (s n) (m+1) (r n) x) ≤ a m := by
    intro m
    filter_upwards [hp, hC, clock.eventually_le_const (by linarith : t < t + 1)]
      with n hn hdn hc
    rw [dist_eq_norm]
    exact discrete_tail (pairHeat_norm b hn.le) (heatOp_norm _) (heat_decompose b hn)
      hn.le hdn _ _ _ hc
  obtain ⟨y,hy,hv⟩ := approximation_limit ha hw hu
  rwa [← tendsto_nhds_unique hv (rotor_series b ht x)]

end Pendulum.Spherical
