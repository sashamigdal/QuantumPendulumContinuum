module

public import Spherical.Duhamel
public import Spherical.Strong

/-!
# The limiting contraction semigroup and its infinitesimal generator

Two independent approximating clocks may be added before taking the
strong limit. For the derivative at zero, the first Dyson correction is
an integral over a shrinking interval. Its average tends to Vx by joint
strong continuity of the free evolution. The remaining tail is O(t²).
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set

variable {δ : ℕ → ℝ} {P D : ℕ → Op} {V : Op} {C : ℝ}
  (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
  (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
  (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
  (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))

include hd hp hP hD he hv in
theorem dysonOp_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dysonOp V (s+t) = dysonOp V s * dysonOp V t := by
  let r := fun u n => ⌊u / (2 * (δ n)^2)⌋₊
  have h (u : ℝ) (hu : 0 ≤ u) : Strong (fun n => P n ^ r u n) (dysonOp V u) :=
    ⟨⟨1, hP.mono fun _ hn => power_bound hn _⟩,
      dysonOp_strong (r := r u) hd hp hP hD he hv hu (floor_clock hd hp hu)⟩
  have hc : Tendsto (fun n => ((r s n + r t n : ℕ) : ℝ) * (2 * (δ n)^2)) atTop (𝓝 (s+t)) := by
    simp only [Nat.cast_add, add_mul]
    exact (floor_clock hd hp hs).add (floor_clock hd hp ht)
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := dysonOp_strong hd hp hP hD he hv (add_nonneg hs ht) hc v
  have h₂ := ((h _ hs).mul (h _ ht)).point v
  simp only [pow_add] at h₁
  exact tendsto_nhds_unique h₁ h₂

private theorem heat_deriv (i : ℕ) :
    HasDerivWithinAt (fun t => heatOp t (basis i))
      ((-(i.sqrt:ℂ) * (i.sqrt + 1) / 4) • basis i) (Ici 0) 0 := by
  have hd := (((((hasDerivAt_id' (0:ℝ)).neg).mul_const (i.sqrt:ℝ)).mul_const
    ((i.sqrt:ℝ)+1)).div_const 4).exp.ofReal_comp.smul_const (basis i)
  have hh : HasDerivAt (fun t => (freeHeat t i.sqrt : ℂ) • basis i)
      ((-(i.sqrt:ℂ) * (i.sqrt + 1) / 4) • basis i) 0 := by
    simpa [freeHeat] using hd
  apply hh.hasDerivWithinAt.congr_of_eventuallyEq _ (heatOp_basis le_rfl i)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact heatOp_basis hs i

private theorem moving_average (F : ℝ × ℝ → Modes) (hf : Continuous F) :
    HasDerivWithinAt (fun t : ℝ => ∫ u in 0..t, F (t,u)) (F (0,0)) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show (Ici (0:ℝ) \ {0}) = Ioi 0 by
    ext t; simp [lt_iff_le_and_ne, ne_comm]]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (0,0))) _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)]
    with t ht hlt
  change 0 < t at ht
  change t < η at hlt
  have hu (u : ℝ) (hu : u ∈ Set.uIoc 0 t) : ‖F (t,u) - F (0,0)‖ ≤ ε/2 := by
    rw [uIoc_of_le ht.le] at hu
    rw [← dist_eq_norm]
    apply (hh ?_).le
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos ht, abs_of_pos hu.1] using
      (show max t u < η from max_lt hlt (hu.2.trans_lt hlt))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hu
  have hc : Continuous (fun u => F (t,u)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_const, sub_zero, abs_of_pos ht] at hi
  rw [slope_def_module, intervalIntegral.integral_same, sub_zero, sub_zero, dist_eq_norm]
  have he : t⁻¹ • (∫ u in 0..t, F (t,u)) - F (0,0) =
      t⁻¹ • ((∫ u in 0..t, F (t,u)) - t • F (0,0)) := by
    rw [smul_sub, inv_smul_smul₀ ht.ne']
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact ((inv_mul_le_iff₀ ht).mpr (hi.trans_eq (mul_comm _ _))).trans_lt (half_lt_self hε)

private theorem first_iterate_deriv (V : Op) (i : ℕ) :
    HasDerivWithinAt (fun t => dysonTerm V 1 t (basis i))
      ((-(i.sqrt:ℂ) * (i.sqrt + 1) / 4) • basis i + V (basis i)) (Ici 0) 0 := by
  let F : ℝ × ℝ → Modes := fun z => heatOp (z.1-z.2) (V (heatOp z.2 (basis i)))
  have hf : Continuous F := heatOp_joint.comp ((continuous_fst.sub continuous_snd).prodMk
    (V.continuous.comp ((heatOp_strong _).comp continuous_snd)))
  have h := (heat_deriv i).add (moving_average F hf)
  have he : F (0,0) = V (basis i) := by simp [F, heatOp_initial_eq]
  rw [he] at h
  simpa only [dysonTerm, Pi.add_def, F] using h

include hd hp hP hD he hv

private theorem remainder_deriv (i : ℕ) :
    HasDerivWithinAt (fun t => dysonOp V t (basis i) - dysonTerm V 1 t (basis i))
      0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show (Ici (0:ℝ) \ {0}) = Ioi 0 by
    ext t; simp [lt_iff_le_and_ne, ne_comm]]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t * (C^2 / 2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const (C^2 / 2) |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hh := dysonOp_tail hd hp hP hD he hv ht.le 1 (basis i)
  norm_num [Nat.factorial] at hh
  have hz : dysonOp V 0 (basis i) - dysonTerm V 1 0 (basis i) = 0 := by
    simp [dysonTerm, dysonOp_initial, heatOp_initial_eq]
  rw [slope_def_module, hz, sub_zero, sub_zero, sub_zero, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ht]
  exact hh.trans_eq (by ring)

/-- Right derivative at time zero on a complete set of spherical harmonics.
The free Laplacian contributes −l(l+1)/4, and the perturbation contributes V. -/
theorem dysonOp_generator (i : ℕ) :
    HasDerivWithinAt (fun t => dysonOp V t (basis i))
      ((-(i.sqrt:ℂ) * (i.sqrt + 1) / 4) • basis i + V (basis i)) (Ici 0) 0 := by
  have h := (remainder_deriv hd hp hP hD he hv i).add (first_iterate_deriv V i)
  simpa only [Pi.add_def, sub_add_cancel, zero_add] using h

end Pendulum.Spherical
