module

public import Spherical.LoopContinuousFK
public import Spherical.Trotter
public import Spherical.LoopSites
public import Spherical.Cyclic

/-!
# Two-arc Feynman–Kac identity from the loop distributions

Use a separate regular grid on each arc. At finite mesh the integral of
the product of the sampled weights is the trace of the corresponding
heat word divided by the free mass. Continuous paths give the limit on
the probability side, and Hilbert–Schmidt convergence of each product
gives the limit on the trace side.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology Finset

private theorem finish_prefix (p : Step) (n : ℕ) (L : List Step) (s : ℝ) :
    finish s (List.replicate n p ++ L) = finish (s + n*p.1) L := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,finish,ih]
    push_cast
    congr 1
    ring

private theorem obs_prefix (p : Step) (n : ℕ) (L : List Step) (s : ℝ) (w : Sample) :
    obs s (List.replicate n p ++ L) w =
      (∏ i ∈ range n, p.2 (w (s+i*p.1))) * obs (s+n*p.1) L w := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,obs,ih,prod_range_succ']
    push_cast
    simp only [zero_mul,add_zero,show ∀ x : ℝ, s+(x+1)*p.1 = s+p.1+x*p.1 by intro x; ring]
    ring

private def segment (b t : ℝ) (n : ℕ) : List Step :=
  List.replicate (n+1) (t/((n:ℝ)+1), killing b (t/((n:ℝ)+1)))

private theorem finish_segment (b t : ℝ) (n : ℕ) (L : List Step) (s : ℝ) :
    finish s (segment b t n ++ L) = finish (s+t) L := by
  rw [segment,finish_prefix]
  simp only [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)]

private theorem obs_segment (b t : ℝ) (n : ℕ) (L : List Step) (s : ℝ) (w : Sample) :
    obs s (segment b t n ++ L) w =
      (∏ i ∈ range (n+1), killing b (t/((n:ℝ)+1)) (w (s+i*(t/((n:ℝ)+1))))) *
        obs (s+t) L w := by
  rw [segment,obs_prefix]
  simp only [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)]

private theorem segment_pos (b : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ)
    {p : Step} (hp : p ∈ segment b t n) : 0 < p.1 := by
  rw [(List.mem_replicate.mp hp).2]
  exact div_pos ht (by positivity)

/-- For the continuous loop with the pinned heat distributions, the two
occupation integrals give precisely the trace of the two rotor factors. -/
theorem grid_fk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℝ → Ω → Point) (hm : ∀ s, Measurable (Y s)) (hc : ∀ ω, Continuous (fun s => Y s ω))
    (b c : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hfd : ∀ L : List Step, L ≠ [] → (∀ p ∈ L, 0 < p.1) → finish 0 L = t+u →
      (mass (t+u) : ℂ) * (∫ ω, obs 0 L (fun s => Y s ω) ∂μ) = diagonalTrace (opWord L)) :
    (mass (t+u) : ℂ) * (∫ ω, (Real.exp (-(∫ s in (0:ℝ)..t, b^2/16*(1-height (Y s ω)^2))
      - (∫ s in t..t+u, c^2/16*(1-height (Y s ω)^2))) : ℂ) ∂μ) = form (rotor b t) (rotor c u) := by
  have hl := (loop_expectation_limit (μ := μ) Y hm hc b c ht hu).const_mul (mass (t+u) : ℂ)
  refine tendsto_nhds_unique (hl.congr' ?_) (trotter_trace b c ht hu)
  filter_upwards with n
  have hn : segment b t n ++ segment c u n ≠ [] := by
    simp [segment]
  have hp : ∀ p ∈ segment b t n ++ segment c u n, 0 < p.1 := by
    intro p h
    exact (List.mem_append.mp h).elim (segment_pos b ht n) (segment_pos c hu n)
  have hend : finish 0 (segment b t n ++ segment c u n) = t+u := by
    rw [finish_segment, zero_add, ← List.append_nil (segment c u n), finish_segment, finish]
  have hobs (ω : Ω) : obs 0 (segment b t n ++ segment c u n) (fun s => Y s ω) =
      (∏ i ∈ range (n+1), killing b (t/((n:ℝ)+1)) (Y (i*(t/((n:ℝ)+1))) ω)) *
      (∏ i ∈ range (n+1), killing c (u/((n:ℝ)+1)) (Y (t+i*(u/((n:ℝ)+1))) ω)) := by
    rw [obs_segment, zero_add, ← List.append_nil (segment c u n), obs_segment, obs, mul_one]
    simp only [zero_add]
  have hf := hfd _ hn hp hend
  simp only [hobs] at hf
  simp only [opWord,segment,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate] at hf
  exact hf

end Pendulum.Spherical.Loop
