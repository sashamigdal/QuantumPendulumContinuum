module

public import Spherical.DifferencePath
public import Spherical.FixedAngles
public import Spherical.ReturnLower
public import Spherical.PathProbability

/-!
# Damping from one uninterrupted stretch of a closed walk

A stretch of six times j steps suffices whenever N ≤ K j, with K fixed.
Near π we use j pairs for smoothing at each end and j pairs for the gap.
At angles away from π we use the compact-angle estimate on the same stretch.
The lower bound for the full return mass compensates the loss from smoothing
even when N (π − β)² is small.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

private theorem sparse_scale {N j : ℕ} {δ K : ℝ} (hn : 0 < N) (hj : 0 < j)
    (hd : 0 < δ) (hk : 0 < K) (hr : (N:ℝ) ≤ K * j) :
    2 + 56 / (2 * (j:ℝ) * (gap * δ^2)) ≤
      (8 + 112*K/gap) * ((1 + 1 / (N * δ^2)) / 4) := by
  have hg := gap_pos
  have h : 56 / (2 * (j:ℝ) * (gap * δ^2)) ≤ 28*K/gap * (1/(N*δ^2)) := by
    field_simp
    linarith only [hr]
  refine (add_le_add le_rfl h).trans ?_
  calc
    _ ≤ (2 + 28*K/gap * (1/(N*δ^2))) + (28*K/gap + 2*(1/(N*δ^2))) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

private theorem sparse_floor {β₀ : ℝ} (hl : 0 < β₀) :
    ∃ s : ℝ, 0 < s ∧ ∀ β : ℝ, β₀ ≤ β → Real.pi / 4 ≤ Real.pi - β → s ≤ Real.sin β := by
  by_cases h : β₀ ≤ 3 * Real.pi / 4
  · obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h)
      Real.continuous_sin.continuousOn
    refine ⟨_,Real.sin_pos_of_pos_of_lt_pi (hl.trans_le hx.1)
      (by linarith [hx.2,Real.pi_pos]),fun β hβ hd => hmin ?_⟩
    exact ⟨hβ,by linarith⟩
  exact ⟨1,zero_lt_one,fun β hβ hd => by linarith⟩

theorem sparse_arc_decay {β₀ a K : ℝ} (hl : 0 < β₀) (ha : 0 < a) (hK : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N j : ℕ} {β b : ℝ} {X Y : Op} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N),
      Even N → β₀ ≤ β → a ≤ |b| → 12 ≤ j → (N : ℝ) ≤ K * j →
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * physicalStep β b ^ (6*j) * Y)‖ ≤
        C * (closedPathMeasure β hb N hs).real Set.univ *
          Real.exp (-c * (N * (Real.pi-β)^2)) := by
  obtain ⟨s,hsp,hsin⟩ := sparse_floor hl
  obtain ⟨M,d,hM,hd,hf⟩ := fixed_arc_decay hsp ha
  obtain ⟨p,hp,hg⟩ := pair_pow_gap ha
  let c := min (p/K) (d / (K * Real.pi^2))
  let C := M + (8 + 112*K/gap)
  have hgap := gap_pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C,c,by unfold C; positivity,hc,?_⟩
  intro N j β b X Y hb hs he hβ hb' hj hr hx hy
  let W := (closedPathMeasure β hb N hs).real Set.univ
  have hw : 1 ≤ W := closedPathMeasure_ge_one β hb N hs he
  have hw' : 0 ≤ W := zero_le_one.trans hw
  have hn : 0 < N := by omega
  have hj' : 0 < j := by omega
  have hδ : 0 < Real.pi - β := sub_pos.mpr hb.2
  have hr' := mul_le_mul_of_nonneg_left hr hc.le
  rcases le_total (Real.pi-β) (Real.pi/4) with hu | hu
  · have hlow : (1 + 1 / (N * (Real.pi-β)^2)) / 4 ≤ W := by
      have h := fullStep_trace_lower (source_angle hb) hs he
      rw [sub_sub_cancel,← closedPathMeasure_trace _ hb _ hs,Complex.ofReal_re] at h
      exact h
    have hscale := (sparse_scale hn hj' hδ hK hr).trans
      (mul_le_mul (show 8 + 112*K/gap ≤ C by unfold C; linarith only [hM])
        hlow (by positivity) (by unfold C; positivity))
    have hpow := hg hδ hu hb' j
    have hcp : c*K ≤ p := (le_div_iff₀ hK).mp (min_le_left _ _)
    have hcN : c*N ≤ (j:ℝ)*p := by
      linarith only [hr',mul_le_mul_of_nonneg_right hcp (Nat.cast_nonneg (α := ℝ) j)]
    have hstep : physicalStep β b ^ (6*j) =
        phase b * pair (Real.pi-β) b ^ (j+j+j) * phase (-b) := by
      have h := physical_even (Real.pi-β) b (j+j+j) ⟨hδ,hu⟩
      rwa [sub_sub_cancel,show 2*(j+j+j) = 6*j by omega] at h
    obtain ⟨hhs,hbnd⟩ := pair_smoothing_sharp _ b hδ hu (show 2 ≤ j by omega)
    rw [hstep,← mul_assoc X,← mul_assoc X,mul_assoc _ (phase (-b))]
    refine long_trace (product_unit hx (phase_norm _).le) (product_unit (phase_norm _).le hy)
      hhs (hbnd.trans (Real.sqrt_le_sqrt hscale))
      (mul_nonneg (by unfold C; positivity) hw') (hpow.trans (Real.exp_le_exp.mpr ?_))
    linarith only [mul_le_mul_of_nonneg_right hcN (sq_nonneg (Real.pi-β))]
  · have hfix := hf (N := 6*j) (m := 6*j) hb (hsin _ hβ hu) hb' (by omega) (by omega) hx hy
    have hm : M ≤ C * W :=
      (show M ≤ C by unfold C; exact le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by unfold C; positivity) hw)
    refine hfix.trans (mul_le_mul hm (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (hM.le.trans hm))
    have hcd : c*(K*Real.pi^2) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hsq := pow_le_pow_left₀ hδ.le (sub_le_self Real.pi hb.1.le) 2
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hcd (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hr' (sq_nonneg Real.pi),
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c * N),
      show 0 ≤ d * j by positivity]

end Pendulum.Spherical
