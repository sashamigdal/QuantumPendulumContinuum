module

public import Spherical.VorticityAverage
public import Spherical.DiagonalContact
public import Spherical.AngleSubstitution

/-!
# Contact sum with a continuous window in the mark separation

The window acts on distinct marks only. The coincident term retains
its original minus sign and its factor 1/N. The weighted sum converges
for each positive scaled angle and is bounded on compact intervals
of these angles. No lower bound on the magnitude of the field is needed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

/-- The weighted contact sum under the closed polygon probability.
For angles or lengths outside its domain we use the zero extension. -/
def contactWindow (N : ℕ) (w : C(ℝ,ℂ)) (h : ℝ) (e : Point) (β : ℝ) : ℂ :=
  if hb : 0 < β ∧ β < Real.pi then
    if hs : 6 ≤ N then
      if he : Even N then
        (∑ m ∈ Finset.Ico 1 N, w ((m:ℝ)/N) * (vorticityValues N m β h e hb hs he).2) /
          (N:ℂ) - diagonalContact N β h e hb hs he
      else 0
    else 0
  else 0

/-- The two parities have equal weights. The coincident term tends to zero. -/
def limitingContactWindow (w : C(ℝ,ℂ)) (h ξ : ℝ) : ℂ :=
  ∫ x in Set.Ioo (0:ℝ) 1,
    (w x * (vorticityLimits true (x,ξ,h)).2 + w x * (vorticityLimits false (x,ξ,h)).2)/2

theorem contactWindow_eq {N : ℕ} {β : ℝ} (w : C(ℝ,ℂ)) (h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    contactWindow N w h e β =
      (∑ m ∈ Finset.Ico 1 N, w ((m:ℝ)/N) * (vorticityValues N m β h e hb hs he).2) /
        (N:ℂ) - diagonalContact N β h e hb hs he := by
  rw [contactWindow,dite_eq_left hb,dite_eq_left hs,dite_eq_left he]

theorem contactWindow_limit {N : ℕ → ℕ} {a b ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (w : C(ℝ,ℂ)) (h : ℝ) (e : Point) (ha : 0 < a) (hb : b < 1)
    (hw : ∀ x, x ∉ Set.Icc a b → w x = 0) (hξ : 0 < ξ) :
    Tendsto (fun n => contactWindow (N n) w h e (Real.pi-ξ/Real.sqrt (N n))) atTop
      (𝓝 (limitingContactWindow w h ξ)) := by
  have hβ := scaledAngle_mem hN (pow_pos hξ 2)
  simp only [scaledAngle,Real.sqrt_sq hξ.le,Set.mem_Ioo] at hβ
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hβ.and ((hN.eventually (eventually_ge_atTop 6)).and he))
  let M := fun n => N (max n k)
  let β := fun n => Real.pi - ξ/Real.sqrt (M n)
  have hm : Tendsto M atTop atTop :=
    hN.comp (tendsto_atTop_mono (fun n => le_max_left n k) tendsto_id)
  have h₁ (n : ℕ) : 0 < β n ∧ β n < Real.pi := (hk _ (le_max_right n k)).1
  have h₂ (n : ℕ) : 6 ≤ M n := (hk _ (le_max_right n k)).2.1
  have h₃ (n : ℕ) : Even (M n) := (hk _ (le_max_right n k)).2.2
  have hs : Tendsto (fun n => Real.sqrt (M n) * (Real.pi-β n)) atTop (𝓝 ξ) := by
    simpa only [β,sub_sub_cancel] using scaled_mesh hm ξ
  have hv : Tendsto β atTop (𝓝 Real.pi) := by
    have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hm :
      Tendsto (fun n => (M n:ℝ)) atTop atTop)).const_div_atTop ξ
    simpa only [sub_zero,Function.comp_apply,β] using ht.const_sub Real.pi
  have hmark := vorticity_mark_average (fun _ => e) h₁ h₂ h₃ hm hξ hs
    (tendsto_const_nhds (x := h)) w ha hb hw
  have ht := hmark.sub (diagonalContact_limit (fun _ => h) (fun _ => e) h₁ h₂ h₃ hm hv)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← contactWindow_eq w h e (h₁ n) (h₂ n) (h₃ n)]
  simp only [β,M,max_eq_left hn]

theorem contactWindow_bound {a b l u : ℝ}
    (w : C(ℝ,ℂ)) (h : ℝ) (e : Point) (ha : 0 < a) (hb : b < 1)
    (hw : ∀ x, x ∉ Set.Icc a b → w x = 0) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ ξ ∈ Set.Icc l u,
      ‖contactWindow N w h e (Real.pi-ξ/Real.sqrt N)‖ ≤ C := by
  let K := Set.Icc a b ×ˢ Set.Icc l u ×ˢ ({h} : Set ℝ)
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hk : K ⊆ bulk := fun _ p =>
    ⟨ha.trans_le p.1.1,p.1.2.trans_lt hb,hl.trans_le p.2.1.1⟩
  obtain ⟨C,hC,k,hk'⟩ := vorticity_compact_bound K hc hk
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  have ht : Tendsto (fun N : ℕ => u/Real.sqrt N) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop u
  refine ⟨(|L|+1)*C + 4 * polygonRadius (Real.pi/2)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 6,
    ht.eventually_le_const (by positivity : 0 < Real.pi/2)] with N hn hs hu
  intro ξ hξ
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < N := by omega
  have hr : 0 < Real.sqrt N := by positivity
  have hd : 0 < ξ/Real.sqrt N := div_pos (hl.trans_le hξ.1) hr
  have hd' := (div_le_div_of_nonneg_right hξ.2 hr.le).trans hu
  let β := Real.pi - ξ/Real.sqrt N
  have hv : Real.pi/2 ≤ β := by unfold β; linarith
  have hβ : 0 < β ∧ β < Real.pi := ⟨(by positivity : 0 < Real.pi/2).trans_le hv, sub_lt_self _ hd⟩
  by_cases he : Even N
  · rw [contactWindow_eq w h e hβ hs he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((diagonalContact_uniform
      (by positivity) hv N h e hβ hs he).trans (div_le_self (by positivity) hn')))
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((|L|+1)*C) ?_).trans ?_
    · intro m _
      by_cases hm : (m:ℝ)/N ∈ Set.Icc a b
      · have hs' : Real.sqrt N * (Real.pi-β) = ξ := by
          rw [show Real.pi-β = ξ / Real.sqrt N from sub_sub_cancel _ _,mul_div_cancel₀ _ hr.ne']
        rw [norm_mul]
        exact mul_le_mul ((hL _ hm).trans ((le_abs_self _).trans (by linarith)))
          (hk' N m hn β h e hβ hs he ⟨hm,hs' ▸ hξ,rfl⟩) (norm_nonneg _) (by positivity)
      · rw [hw _ hm,zero_mul,norm_zero]
        positivity
    · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
      gcongr
      exact Nat.sub_le _ _
  · rw [contactWindow,dite_eq_left hβ,dite_eq_left hs,dite_eq_right he,norm_zero]
    positivity

end Pendulum.Spherical
