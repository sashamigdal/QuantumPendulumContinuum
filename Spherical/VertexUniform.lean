module

public import Spherical.VertexLimit

/-!
# Uniform vertex limit with the parity of the marks retained

Approximation of an interior separation fraction by either parity costs
at most two sites. This proves continuity of each limiting trace from the
sequential theorem. On a compact set one threshold suffices for both
parities, comparing each walk to its own limiting branch.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

def vertexLimits (even : Bool) (p : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ :=
  let A := vertexHeatTrace even p.1 p.2.1 p.2.2
  let B := heatTrace calculus rotor p.1 p.2.1 0
  (A, B, A/B)

def vertexValues (N m : ℕ) (β h : ℝ) : ℂ × ℂ × ℂ :=
  let A := vertexWalk N m β h
  let B := vertexWalk N m β 0
  (A, B, A/B)

private structure Sample (even : Bool) where
  N : ℕ
  m : ℕ
  δ : ℝ
  h : ℝ
  evenN : Even N
  parity : evenMark m = even

variable {even : Bool}

private def Sample.params (w : Sample even) : ℝ × ℝ × ℝ :=
  ((w.m:ℝ) / w.N, Real.sqrt w.N * w.δ, w.h)

private def Sample.vals (w : Sample even) : ℂ × ℂ × ℂ :=
  vertexValues w.N w.m (Real.pi-w.δ) w.h

private theorem sample_limit {w : ℕ → Sample even} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ bulk) (hN : Tendsto (fun n => (w n).N) atTop atTop)
    (hs : Tendsto (fun n => (w n).params) atTop (𝓝 p)) :
    Tendsto (fun n => (w n).vals) atTop (𝓝 (vertexLimits even p)) ∧
    (∀ᶠ n in atTop, (w n).vals.2.1 ≠ 0) := by
  have he := Eventually.of_forall (f := atTop) fun n => (w n).evenN
  have hpar := Eventually.of_forall (f := atTop) fun n => (w n).parity
  have ha := vertex_limit (m := fun n => (w n).m)
    (δ := fun n => (w n).δ) (h := fun n => (w n).h)
    hN he hpar hp.1 hp.2.1 hp.2.2 hs.fst_nhds hs.snd_nhds.fst_nhds hs.snd_nhds.snd_nhds
  have hb := vertex_normalization (m := fun n => (w n).m) (δ := fun n => (w n).δ)
    hN he hp.1 hp.2.1 hp.2.2 hs.fst_nhds hs.snd_nhds.fst_nhds
  have hn := heatTrace_ne_zero rotor rotor_zero hp.1 hp.2.1 hp.2.2
  exact ⟨ha.prodMk_nhds (hb.prodMk_nhds (ha.div hb hn)), hb.eventually (eventually_ne_nhds hn)⟩

private theorem sample_dense (even : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ bulk) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ w : Sample even, k ≤ w.N ∧ dist p w.params < ε ∧
      dist w.vals (vertexLimits even p) < ε := by
  let N := fun n : ℕ => 2 * (n+1)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by unfold N; omega) tendsto_id
  have hpos (n) : (0:ℝ) < N n := by unfold N; positivity
  let m := fun n => 2 * ⌊p.1 * (N n:ℝ) / 2⌋₊ + (if even then 0 else 1)
  have hpar (n) : evenMark (m n) = even := by
    unfold evenMark m
    cases even <;> simp
  let w := fun n => Sample.mk (N n) (m n) (p.2.1 / Real.sqrt (N n)) p.2.2
    (even_two_mul _) (hpar n)
  have hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 p.1) := by
    have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    have hl := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hn
    have hl' := hl.const_sub p.1
    have hu := hl.const_add p.1
    rw [sub_zero] at hl'
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu
    · filter_upwards with n
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hpos n)]
      have h := Nat.lt_floor_add_one (p.1 * (N n:ℝ) / 2)
      simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) (if even then 0 else 1)]
    · filter_upwards with n
      rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (hpos n)]
      have h := Nat.floor_le (show 0 ≤ p.1 * (N n:ℝ) / 2 by
        have := hp.1
        have := hpos n
        positivity)
      have hb : (((if even then 0 else 1 : ℕ)) : ℝ) ≤ 1 := by split <;> simp
      simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
  have hδ : Tendsto (fun n => Real.sqrt (N n) * (w n).δ) atTop (𝓝 p.2.1) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (mul_div_cancel₀ p.2.1 (Real.sqrt_pos.mpr (hpos n)).ne').symm
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 p) :=
    hm.prodMk_nhds (hδ.prodMk_nhds tendsto_const_nhds)
  have hv := (sample_limit hp hN hs).1
  obtain ⟨n,hn,hs',hv'⟩ := ((hN.eventually (eventually_ge_atTop k)).and
    ((Metric.tendsto_nhds.mp hs ε hε).and (Metric.tendsto_nhds.mp hv ε hε))).exists
  exact ⟨w n, hn, by rwa [dist_comm], hv'⟩

theorem vertexLimits_continuous (even : Bool) : ContinuousOn (vertexLimits even) bulk := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro p q hq
  have hp : Tendsto (fun n => (p n).val) atTop (𝓝 q.val) :=
    (continuous_subtypeVal.tendsto q).comp hq
  choose w hN hd hv using fun n => sample_dense even (p n).property n (1 / ((n:ℝ)+1)) (by positivity)
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 q.val) :=
    hp.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := (sample_limit q.property (tendsto_atTop_mono hN tendsto_id) hs).1
  exact hl.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem uniform_samples (even : Bool) (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K)
    (hk : K ⊆ bulk) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ w : Sample even, k ≤ w.N → w.params ∈ K →
      w.vals.2.1 ≠ 0 ∧ dist w.vals (vertexLimits even w.params) < ε := by
  by_contra! h
  choose w hN hw hbad using h
  obtain ⟨p,hp,φ,hφ,hs⟩ := hc.tendsto_subseq hw
  have hN' : Tendsto (fun n => (w (φ n)).N) atTop atTop :=
    (tendsto_atTop_mono hN tendsto_id).comp hφ.tendsto_atTop
  obtain ⟨hl,hn⟩ := sample_limit (w := w ∘ φ) (hk hp) hN' hs
  have hv := (vertexLimits_continuous even p (hk hp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => hk (hw (φ n))⟩)
  have hd := hl.dist hv
  rw [dist_self] at hd
  obtain ⟨n,hn',he⟩ := (hn.and (hd.eventually_lt_const hε)).exists
  exact he.not_ge (hbad (φ n) hn')

/-- Both the integral and its normalization converge uniformly to the
branch selected by the actual parity of the separation on each walk. -/
theorem vertex_uniform (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N → Even N → ∀ m : ℕ, ∀ δ h : ℝ,
      ((m:ℝ) / N, Real.sqrt N * δ, h) ∈ K →
      (vertexValues N m (Real.pi-δ) h).2.1 ≠ 0 ∧
        dist (vertexValues N m (Real.pi-δ) h)
          (vertexLimits (evenMark m) ((m:ℝ) / N, Real.sqrt N * δ, h)) < ε := by
  choose k hs using fun e => uniform_samples e K hc hk hε
  refine ⟨max (k true) (k false), ?_⟩
  intro N hN he m δ h hp
  have hm : k (evenMark m) ≤ N := by cases evenMark m <;> omega
  exact hs (evenMark m) ⟨N,m,δ,h,he,rfl⟩ hm hp

end Pendulum.Spherical
