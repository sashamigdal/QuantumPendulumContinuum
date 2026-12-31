module

public import Spherical.LoopContinuous
public import Spherical.TrotterStep
public import Spherical.Riemann

/-!
# The Feynman–Kac weight along a continuous spherical loop

The sampled weights multiply over the two arcs. For each continuous
path their product converges to the exponential of the two occupation
integrals. The factors have norm at most one, so the same convergence
holds after integration over paths.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

private theorem occupation_riemann (Y : ℝ → Point) (hY : Continuous Y)
    (b a : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∏ i ∈ range (n+1),
      killing b (t/((n:ℝ)+1)) (Y (a + i * (t/((n:ℝ)+1))))) atTop
      (𝓝 (Real.exp (-(∫ s in a..a+t, b^2/16*(1-height (Y s)^2))) : ℂ)) := by
  let h (n : ℕ) : ℝ := t / ((n:ℝ)+1)
  let f (s : ℝ) : ℝ := b^2/16*(1-height (Y s)^2)
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa [h,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have hp : ∀ᶠ n in atTop, 0 < h n := .of_forall fun n => by unfold h; positivity
  have hs : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ) * h n) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    change t = ((n+1 : ℕ):ℝ) * (t / ((n:ℝ)+1))
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  have hc : Continuous (fun u => f (a+u)) := by unfold f; fun_prop
  have hb (s : ℝ) : ‖f s‖ ≤ b^2/16 := by
    have h0 : 0 ≤ 1-height (Y s)^2 := by
      nlinarith [height_horizontal_sq (Y s), sq_nonneg ‖horizontal (Y s)‖]
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  have hlim := riemann_limit hh hp hs ht.le (fun u => f (a+u))
    (fun n i => f (a+i*h n)) hc.continuousOn
    ⟨b^2/16,.of_forall fun n i _ => hb _⟩
    (fun u _ i _ hi => (hc.tendsto u).comp hi)
  rw [intervalIntegral.integral_comp_add_left f,add_zero] at hlim
  refine hlim.neg.rexp.ofReal.congr' (.of_forall fun n => ?_)
  simp only [killing_apply, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [smul_eq_mul, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold f h
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Occupation integrals for two arcs, with the second starting at the
terminal time of the first. The mesh samples each interval on the left. -/
theorem loop_expectation_limit (Y : ℝ → Ω → Point)
    (hm : ∀ s, Measurable (Y s)) (hc : ∀ ω, Continuous (fun s => Y s ω))
    (b c : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    Tendsto (fun n : ℕ => ∫ ω,
      (∏ i ∈ range (n+1), killing b (t/((n:ℝ)+1)) (Y (i*(t/((n:ℝ)+1))) ω)) *
      (∏ i ∈ range (n+1), killing c (u/((n:ℝ)+1)) (Y (t+i*(u/((n:ℝ)+1))) ω)) ∂μ)
      atTop (𝓝 (∫ ω, (Real.exp (-(∫ s in (0:ℝ)..t, b^2/16*(1-height (Y s ω)^2))
        - (∫ s in t..t+u, c^2/16*(1-height (Y s ω)^2))) : ℂ) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_
    (integrable_const _) ?_ ?_
  · intro n
    refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · exact Finset.measurable_prod _ fun i _ => (killing _ _).measurable.comp (hm _)
    · exact Finset.measurable_prod _ fun i _ => (killing _ _).measurable.comp (hm _)
  · intro n
    filter_upwards with ω
    rw [norm_mul,norm_prod,norm_prod]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
    · exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => killing_bound _ (by positivity) _)
    · exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => killing_bound _ (by positivity) _)
  · filter_upwards with ω
    have h₁ := occupation_riemann _ (hc ω) b 0 ht
    have h₂ := occupation_riemann _ (hc ω) c t hu
    simpa only [zero_add, ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg] using h₁.mul h₂

end Pendulum.Spherical
