module

public import Spherical.WalkMatrix

/-!
# Closing a finite spherical walk by heat regularization

The integral uses the Legendre heat kernel at the actual endpoints
of the open walk. A positive return time gives an absolutely convergent
diagonal series. The product of two Hilbert–Schmidt operators provides
the summable majorant independently of the return time.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset

private theorem by_degree (d : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range (n^2), d i = ∑ l ∈ range n, ∑ j ∈ range (2*l+1), d (l*l+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring, sum_range_add, ih, sum_range_succ _ n, sq]

private theorem damped_bound {s : ℝ} (hs : 0 ≤ s) (d : ℕ → ℂ) (i : ℕ) :
    ‖(freeHeat (4*s) i.sqrt : ℂ) * d i‖ ≤ ‖d i‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freeHeat_pos _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (freeHeat_le_one (by positivity) _)

theorem regularized_trace (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) (s : ℝ) (hs : 0 < s) :
    walkIntegral β L (returnKernel s) =
      ∑' i : ℕ, (freeHeat (4*s) i.sqrt : ℂ) * diagonal (walkMatrix β L) i := by
  let d := diagonal (walkMatrix β L)
  have hd : Summable d := (walkMatrix_class β h L hn).summable
  have hsumm : Summable (fun i : ℕ => (freeHeat (4*s) i.sqrt : ℂ) * d i) :=
    .of_norm (.of_nonneg_of_le (fun _ => norm_nonneg _) (damped_bound hs.le d) hd.norm)
  have hsq := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have hdeg := ((walkCLM β L).hasSum (returnKernel_sum s hs)).tendsto_sum_nat
  apply tendsto_nhds_unique hdeg
  refine hsq.congr' (.of_forall ?_)
  intro n
  simp only [Function.comp_apply, by_degree, map_smul, walk_degree β h, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j hj
  rw [Nat.sqrt_add_eq l (by have := mem_range.mp hj; omega)]

/-- Finite closed-walk trace for arbitrary bounded Borel vertex factors.
The only restrictions are the angular and length ranges of the walk. -/
theorem closedWalk_limit (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    Tendsto (fun s => walkIntegral β L (returnKernel s)) (𝓝[>] (0 : ℝ))
      (𝓝 (diagonalTrace (walkMatrix β L))) := by
  let d := diagonal (walkMatrix β L)
  have hd : Summable d := (walkMatrix_class β h L hn).summable
  have ht (i : ℕ) : Tendsto (fun s : ℝ => (freeHeat (4*s) i.sqrt : ℂ) * d i)
      (𝓝[>] 0) (𝓝 (d i)) := by
    have hc : Continuous (fun s : ℝ => (freeHeat (4*s) i.sqrt : ℂ) * d i) := by
      unfold freeHeat
      fun_prop
    simpa [freeHeat] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have ht' : Tendsto (fun s : ℝ => ∑' i : ℕ, (freeHeat (4*s) i.sqrt : ℂ) * d i)
      (𝓝[>] 0) (𝓝 (∑' i, d i)) :=
    tendsto_tsum_of_dominated_convergence hd.norm ht
      (eventually_mem_nhdsWithin.mono fun _ hs => damped_bound (le_of_lt hs) d)
  exact ht'.congr' (eventually_mem_nhdsWithin.mono fun s hs =>
    (regularized_trace β h L hn s hs).symm)

/-- Endpoint closure, defined before changing to harmonic coordinates. -/
def closedWalk (β : ℝ) (L : List Weight) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s => walkIntegral β L (returnKernel s)

theorem closedWalk_trace (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    closedWalk β L = diagonalTrace (walkMatrix β L) :=
  (closedWalk_limit β h L hn).limUnder_eq

end Pendulum.Spherical
