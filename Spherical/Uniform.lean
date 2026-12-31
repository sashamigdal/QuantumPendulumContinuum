module

public import Spherical.Limit
public import Mathlib.Topology.Sequences

/-!
# Compact-uniform convergence of the two-arc traces

Use the parameters (m/N, √N δ, h). Every point in the interior parameter
domain is a limit of admissible walks. Choosing one sufficiently accurate
walk at each point of a convergent sequence proves continuity of the
limiting traces. Compactness then upgrades the sequential theorem to a
single threshold for all admissible walks in a given compact set.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- The separation fraction, scaled angle and real field. -/
def bulk : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.1}

/-- The three limiting observables are the midpoint trace, free trace
and their ratio. The product metric takes the largest of the three errors. -/
def traceLimits (p : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ :=
  let A := heatTrace calculus rotor p.1 p.2.1 p.2.2
  let B := heatTrace calculus rotor p.1 p.2.1 0
  (A, B, A/B)

/-- The finite observables for one walk length and separation. The index
zero only evaluates constant input sequences. -/
def traceValues (N m : ℕ) (δ h : ℝ) : ℂ × ℂ × ℂ :=
  let A := sphericalTrace (fun _ => N) (fun _ => m) (fun _ => δ) (fun _ => h) 0
  let B := freeTrace calculus (fun _ => N) (fun _ => m) (fun _ => step δ) 0
  (A, B, A/B)

private structure Sample where
  N : ℕ
  m : ℕ
  δ : ℝ
  h : ℝ
  even : Even N
  le : m ≤ N

private def Sample.params (w : Sample) : ℝ × ℝ × ℝ :=
  ((w.m:ℝ) / w.N, Real.sqrt w.N * w.δ, w.h)

private def Sample.vals (w : Sample) : ℂ × ℂ × ℂ :=
  traceValues w.N w.m w.δ w.h

private theorem sample_limit {w : ℕ → Sample} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ bulk) (hN : Tendsto (fun n => (w n).N) atTop atTop)
    (hs : Tendsto (fun n => (w n).params) atTop (𝓝 p)) :
    Tendsto (fun n => (w n).vals) atTop (𝓝 (traceLimits p)) ∧
    (∀ᶠ n in atTop, (w n).vals.2.1 ≠ 0) := by
  obtain ⟨hA,hB,hn,hQ⟩ := continuum_limit (m := fun n => (w n).m)
    (δ := fun n => (w n).δ) (h := fun n => (w n).h)
    hN (Eventually.of_forall fun n => (w n).even) (Eventually.of_forall fun n => (w n).le)
    hp.1 hp.2.1 hp.2.2 hs.fst_nhds hs.snd_nhds.fst_nhds hs.snd_nhds.snd_nhds
  exact ⟨hA.prodMk_nhds (hB.prodMk_nhds hQ), hn⟩

private theorem sample_dense {p : ℝ × ℝ × ℝ} (hp : p ∈ bulk) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ w : Sample, k ≤ w.N ∧ dist p w.params < ε ∧
      dist w.vals (traceLimits p) < ε := by
  let N := fun n : ℕ => 2 * (n+1)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by unfold N; omega) tendsto_id
  have hpos (n) : (0:ℝ) < N n := by unfold N; positivity
  let m := fun n => ⌊p.1 * (N n:ℝ)⌋₊
  have hle (n) : m n ≤ N n := by
    apply le_of_lt
    exact (Nat.floor_lt (mul_nonneg hp.1.le (hpos n).le)).mpr
      (mul_lt_of_lt_one_left (hpos n) hp.2.1)
  let w := fun n => Sample.mk (N n) (m n) (p.2.1 / Real.sqrt (N n)) p.2.2
    (even_two_mul _) (hle n)
  have hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 p.1) := by
    have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    have hl := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hn
    have hl' := hl.const_sub p.1
    rw [sub_zero] at hl'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' tendsto_const_nhds
    · filter_upwards with n
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hpos n)]
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (div_le_iff₀ (hpos n)).mpr (Nat.floor_le (mul_nonneg hp.1.le (hpos n).le))
  have hδ : Tendsto (fun n => Real.sqrt (N n) * (w n).δ) atTop (𝓝 p.2.1) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (mul_div_cancel₀ p.2.1 (Real.sqrt_pos.mpr (hpos n)).ne').symm
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 p) :=
    hm.prodMk_nhds (hδ.prodMk_nhds tendsto_const_nhds)
  have hv := (sample_limit hp hN hs).1
  obtain ⟨n,hn,hs',hv'⟩ := ((hN.eventually (eventually_ge_atTop k)).and
    ((Metric.tendsto_nhds.mp hs ε hε).and (Metric.tendsto_nhds.mp hv ε hε))).exists
  exact ⟨w n, hn, by rwa [dist_comm], hv'⟩

/-- Joint continuity of the numerator, denominator and normalized limit. -/
theorem traceLimits_continuous : ContinuousOn traceLimits bulk := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro p q hq
  have hp : Tendsto (fun n => (p n).val) atTop (𝓝 q.val) :=
    (continuous_subtypeVal.tendsto q).comp hq
  choose w hN hd hv using fun n => sample_dense (p n).property n (1 / ((n:ℝ)+1)) (by positivity)
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 q.val) :=
    hp.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := (sample_limit q.property (tendsto_atTop_mono hN tendsto_id) hs).1
  exact hl.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem uniform_samples (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ w : Sample, k ≤ w.N → w.params ∈ K →
      w.vals.2.1 ≠ 0 ∧ dist w.vals (traceLimits w.params) < ε := by
  by_contra! h
  choose w hN hw hbad using h
  obtain ⟨p,hp,φ,hφ,hs⟩ := hc.tendsto_subseq hw
  have hN' : Tendsto (fun n => (w (φ n)).N) atTop atTop :=
    (tendsto_atTop_mono hN tendsto_id).comp hφ.tendsto_atTop
  obtain ⟨hl,hn⟩ := sample_limit (w := w ∘ φ) (hk hp) hN' hs
  have hv := (traceLimits_continuous p (hk hp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => hk (hw (φ n))⟩)
  have hd := hl.dist hv
  rw [dist_self] at hd
  obtain ⟨n,hn',he⟩ := (hn.and (hd.eventually_lt_const hε)).exists
  exact he.not_ge (hbad (φ n) hn')

/-- Compact-uniform form of (S38.14), simultaneously for the midpoint
trace, the free trace and their ratio. The free denominator is uniformly
nonzero for all sufficiently large even lengths in the given compact set. -/
theorem continuum_uniform (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N → Even N → ∀ m : ℕ, m ≤ N → ∀ δ h : ℝ,
      ((m:ℝ) / N, Real.sqrt N * δ, h) ∈ K →
      (traceValues N m δ h).2.1 ≠ 0 ∧
        dist (traceValues N m δ h) (traceLimits ((m:ℝ) / N, Real.sqrt N * δ, h)) < ε := by
  obtain ⟨k,hk'⟩ := uniform_samples K hc hk hε
  exact ⟨k, fun N hN he m hm δ h hp => hk' ⟨N,m,δ,h,he,hm⟩ hN hp⟩

end Pendulum.Spherical
