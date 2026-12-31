module

public import Spherical.Vorticity

/-!
# Compact-uniform convergence with two separated vorticities

The approximation by even lengths uses a half-size mesh for the mark
and then adds zero or one site. This gives both parity branches.
The phase direction is unrestricted throughout.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

def vorticityLimits (even : Bool) (p : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  let V := pairHeatTrace even p.1 p.2.1 p.2.2
  (V,V / heatTrace calculus rotor p.1 p.2.1 0)

def vorticityValues (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) : ℂ × ℂ :=
  let F := fun X => (pairWeight m β X:ℂ) * vertexObservable N m β h e X
  ((N:ℂ) * ∫ X, F X ∂closedPathMeasure β hb N hs,
   (N:ℂ) * ∫ X, F X ∂closedPathProbability β hb N hs he)

private structure MarkedSample (even : Bool) where
  N : ℕ
  m : ℕ
  β : ℝ
  h : ℝ
  e : Point
  angle : 0 < β ∧ β < Real.pi
  size : 6 ≤ N
  evenN : Even N
  parity : evenMark m = even

variable {even : Bool}

private def MarkedSample.params (w : MarkedSample even) : ℝ × ℝ × ℝ :=
  ((w.m:ℝ) / w.N, Real.sqrt w.N * (Real.pi-w.β), w.h)

private def MarkedSample.vals (w : MarkedSample even) : ℂ × ℂ :=
  vorticityValues w.N w.m w.β w.h w.e w.angle w.size w.evenN

private theorem marked_sample_limit {w : ℕ → MarkedSample even} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ bulk) (hN : Tendsto (fun n => (w n).N) atTop atTop)
    (hs : Tendsto (fun n => (w n).params) atTop (𝓝 p)) :
    Tendsto (fun n => (w n).vals) atTop (𝓝 (vorticityLimits even p)) := by
  obtain ⟨ha,hb⟩ := vorticity_limit (m := fun n => (w n).m) (h := fun n => (w n).h)
    (fun n => (w n).e) (fun n => (w n).angle) (fun n => (w n).size) (fun n => (w n).evenN)
    hN (.of_forall fun n => (w n).parity) hp.1 hp.2.1 hp.2.2 hs.fst_nhds hs.snd_nhds.fst_nhds
    hs.snd_nhds.snd_nhds
  exact ha.prodMk_nhds hb

private theorem marked_sample_dense (even : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ bulk) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ w : MarkedSample even, k ≤ w.N ∧ dist p w.params < ε ∧
      dist w.vals (vorticityLimits even p) < ε := by
  let j := fun n : ℕ => n+3
  let N := fun n => 2*j n
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun n => show n ≤ j n by unfold j; omega) tendsto_id
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => show j n ≤ N n by unfold N; omega) hj
  have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hn (n) : 0 < (N n:ℝ) := by unfold N j; positivity
  let r : ℕ := if even then 0 else 1
  let m := fun n => 2*⌊p.1*j n⌋₊ + r
  have hpar (n) : evenMark (m n) = even := by
    unfold evenMark m r
    cases even <;> simp
  have hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 p.1) := by
    have h := (mark_floor_limit hj hp.1).add (hN'.const_div_atTop r)
    rw [add_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    simp only [N,m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  let d := fun n => min (Real.pi/2) (p.2.1 / Real.sqrt (N n))
  have hd (n) : 0 < d n ∧ d n < Real.pi :=
    ⟨lt_min (by positivity) (div_pos hp.2.2 (Real.sqrt_pos.mpr (hn n))),
      (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])⟩
  let w := fun n => MarkedSample.mk (N n) (m n) (Real.pi-d n) p.2.2 north (source_angle (hd n))
    (by unfold N j; omega) (even_two_mul _) (hpar n)
  have hs' : Tendsto (fun n => Real.sqrt (N n) * (Real.pi - (w n).β)) atTop (𝓝 p.2.1) := by
    have ht := (Real.tendsto_sqrt_atTop.comp hN').const_div_atTop p.2.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_le_const (by positivity : 0 < Real.pi/2)] with n hn'
    change p.2.1 / Real.sqrt (N n) ≤ Real.pi/2 at hn'
    simp only [w,d,sub_sub_cancel,min_eq_right hn']
    exact (mul_div_cancel₀ p.2.1 (Real.sqrt_pos.mpr (hn n)).ne').symm
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 p) :=
    hm.prodMk_nhds (hs'.prodMk_nhds tendsto_const_nhds)
  have hv := marked_sample_limit hp hN hs
  obtain ⟨n,hn',hs₁,hv₁⟩ := ((hN.eventually (eventually_ge_atTop k)).and
    ((Metric.tendsto_nhds.mp hs ε hε).and (Metric.tendsto_nhds.mp hv ε hε))).exists
  exact ⟨w n, hn', by rwa [dist_comm], hv₁⟩

theorem vorticityLimits_continuous (even : Bool) : ContinuousOn (vorticityLimits even) bulk := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro p q hq
  have hp : Tendsto (fun n => (p n).val) atTop (𝓝 q.val) :=
    (continuous_subtypeVal.tendsto q).comp hq
  choose w hN hd hv using fun n => marked_sample_dense even (p n).property n (1 / ((n:ℝ)+1)) (by positivity)
  have hs : Tendsto (fun n => (w n).params) atTop (𝓝 q.val) :=
    hp.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := marked_sample_limit q.property (tendsto_atTop_mono hN tendsto_id) hs
  exact hl.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem marked_uniform (even : Bool) (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K)
    (hk : K ⊆ bulk) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ w : MarkedSample even, k ≤ w.N → w.params ∈ K →
      dist w.vals (vorticityLimits even w.params) < ε := by
  by_contra! h
  choose w hN hw hbad using h
  obtain ⟨p,hp,φ,hφ,hs⟩ := hc.tendsto_subseq hw
  have hN' : Tendsto (fun n => (w (φ n)).N) atTop atTop :=
    (tendsto_atTop_mono hN tendsto_id).comp hφ.tendsto_atTop
  have hl := marked_sample_limit (w := w ∘ φ) (hk hp) hN' hs
  have hv := (vorticityLimits_continuous even p (hk hp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => hk (hw (φ n))⟩)
  have hd := hl.dist hv
  rw [dist_self] at hd
  obtain ⟨n,hn⟩ := (hd.eventually_lt_const hε).exists
  exact hn.not_ge (hbad (φ n))

/-- One threshold works on every compact set of separated marks,
positive scaled angles and bounded fields, for both parities. -/
theorem vorticity_uniform (K : Set (ℝ × ℝ × ℝ)) (hc : IsCompact K) (hk : K ⊆ bulk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N m : ℕ, k ≤ N → ∀ (β h : ℝ) (e : Point)
      (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N),
      ((m:ℝ) / N, Real.sqrt N * (Real.pi-β), h) ∈ K →
      dist (vorticityValues N m β h e hb hs he)
        (vorticityLimits (evenMark m) ((m:ℝ) / N, Real.sqrt N * (Real.pi-β), h)) < ε := by
  choose k h using fun b => marked_uniform b K hc hk hε
  refine ⟨max (k true) (k false),?_⟩
  intro N m hN β f e hb hs he hp
  have hm : k (evenMark m) ≤ N := by cases evenMark m <;> omega
  exact h (evenMark m) ⟨N,m,β,f,e,hb,hs,he,rfl⟩ hm hp

end Pendulum.Spherical
