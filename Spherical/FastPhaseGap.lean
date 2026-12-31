module

public import Spherical.PhaseOscillation

/-!
# Damping faster than the free scale for divergent fields

A large phase has arbitrarily small compression to any fixed finite
set of modes. Thus one of two consecutive steps has to dissipate at
the cutoff scale, or the product is already a strict contraction.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset
open scoped ComplexConjugate

private theorem phase_entry (i j : ℕ) :
    Tendsto (fun b : ℝ => phase (2*b) (basis i) j) (Bornology.cobounded ℝ) (𝓝 0) := by
  let F : C(Point,ℂ) := ⟨fun x => conj (mode j x) * mode i x, by fun_prop⟩
  refine (phase_oscillation F).congr' (.of_forall fun b => ?_)
  dsimp only
  rw [← fourier_mode,← fourier_phase,fourier_continuous_apply]
  simp only [F,ContinuousMap.coe_mk,mul_apply,mul_assoc,mul_comm (mode i _)]

private theorem phase_column (L i : ℕ) :
    Tendsto (fun b : ℝ => ‖lowModes L (phase (2*b) (basis i))‖)
      (Bornology.cobounded ℝ) (𝓝 0) := by
  have h := tendsto_finsetSum (range (L*L)) fun j _ => (phase_entry i j).norm.pow 2
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at h
  simp only [← lowModes_sq] at h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

private theorem low_expansion (L : ℕ) (v : Modes) :
    lowModes L v = ∑ i ∈ range (L*L), v i • basis i := by
  apply lp.ext
  funext j
  rw [lowModes_apply,FunLike.coe_sum,Finset.sum_apply]
  have hz (i : ℕ) (_ : i ∈ range (L*L)) (hi : i ≠ j) : (v i • basis i) j = 0 := by
    change v i * basis i j = 0
    rw [basis,lp.single_apply_ne _ _ _ (Ne.symm hi),mul_zero]
  by_cases h : j < L*L
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem j (mem_range.mpr h) hz]
    change v j = v j * basis j j
    simp [basis]
  · rw [ite_eq_right h]
    exact (sum_eq_zero (fun i hi => hz i hi (by have := mem_range.mp hi; omega))).symm

private theorem low_overlap (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {b : ℝ}, B ≤ |b| → ∀ v : Modes,
      ‖lowModes L (phase (2*b) (lowModes L v))‖ ≤ ‖v‖ / 2 := by
  have h := tendsto_finsetSum (range (L*L)) fun i _ => phase_column L i
  rw [sum_const_zero] at h
  obtain ⟨B,_,hb⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (h.eventually_le_const (by norm_num : (0:ℝ) < 1/2))
  refine ⟨max 1 B,by positivity,?_⟩
  intro b h' v
  have ht := hb (show b ∈ {b : ℝ | B ≤ ‖b‖} from
    (le_max_right _ _).trans h')
  rw [low_expansion L v,map_sum,map_sum]
  simp only [map_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (L*L), ‖v‖ * ‖lowModes L (phase (2*b) (basis i))‖ := by
      refine sum_le_sum (fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg v)]

private theorem cutoff_energy {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4) {L : ℕ}
    (hL : L*β ≤ 1) (v : Modes) :
    ‖step β v‖^2 + gap * (L:ℝ)^2 * β^2 * ‖highModes L v‖^2 ≤ ‖v‖^2 := by
  refine hasSum_le ?_ ((parseval _).add ((parseval _).mul_left _)) (parseval _)
  intro i
  simp only [step_apply β hd hu,highModes_apply,← Nat.sqrt_lt,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  split
  next hi =>
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one _ β hd hu)
  next hi =>
    have h := p_cutoff _ L β hd hu (le_of_not_gt hi) hL
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖v i‖)]

theorem fast_phase_gap (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {β b : ℝ}, 0 < β → β ≤ Real.pi/4 → L*β ≤ 1 → B ≤ |b| →
      ‖(phase (2*b) * fullStep β)^2‖ ≤ Real.exp (-(gap * (L:ℝ)^2 * β^2 / 64)) := by
  obtain ⟨B,hB,hsep⟩ := low_overlap L
  refine ⟨B,hB,?_⟩
  intro β b hd hu hL hb
  rw [fullStep_eq_step _ ⟨hd,hu⟩,sq,mul_assoc,← mul_assoc (step β)]
  refine (norm_mul_le _ _).trans ?_
  rw [phase_norm,one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  let w := phase (2*b) (step β v)
  let r := gap * (L:ℝ)^2 * β^2
  change ‖step β w‖ ≤ Real.exp (-(r/64)) * ‖v‖
  have hr : 0 ≤ r := by unfold r; have := gap_pos; positivity
  have hr' : r ≤ 1 := by unfold r; linarith [p_cutoff L L β hd hu le_rfl hL,sq_nonneg (p L β)]
  have hT := contraction (step_norm β) v
  have hD : ‖w‖ ≤ ‖step β v‖ := contraction (phase_norm _).le _
  have hE : ‖step β w‖^2 + r * (‖highModes L v‖^2 + ‖highModes L w‖^2) ≤ ‖v‖^2 := by
    unfold r
    linarith [cutoff_energy hd hu hL v,cutoff_energy hd hu hL w,
      pow_le_pow_left₀ (norm_nonneg _) hD 2]
  have hH : ‖highModes L (step β v)‖ ≤ ‖highModes L v‖ := by
    have h : highModes L (step β v) = step β (highModes L v) := by
      apply lp.ext
      funext i
      rw [highModes_apply,step_apply β hd hu,step_apply β hd hu,highModes_apply]
      split <;> simp
    rw [h]
    exact contraction (step_norm β) _
  have hw : ‖step β w‖ ≤ ‖highModes L w‖ + ‖highModes L v‖ + ‖v‖/2 := by
    have h₁ := norm_le_norm_sub_add w (lowModes L w)
    have h₂ := norm_le_norm_sub_add (lowModes L w)
      (lowModes L (phase (2*b) (lowModes L (step β v))))
    rw [← map_sub] at h₂
    have h₃ : ‖w - phase (2*b) (lowModes L (step β v))‖ ≤ ‖highModes L v‖ := by
      unfold w
      rw [← map_sub]
      exact (contraction (phase_norm _).le _).trans hH
    have h₄ := (contraction (lowModes_norm L) _).trans h₃
    change ‖w‖ ≤ ‖highModes L w‖ + _ at h₁
    linarith [contraction (step_norm β) w,hsep hb (step β v)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
  by_cases h : ‖step β w‖ ≤ 3/4 * ‖v‖
  · linarith [pow_le_pow_left₀ (norm_nonneg _) h 2,
      mul_le_mul_of_nonneg_right hr' (sq_nonneg ‖v‖),sq_nonneg ‖v‖]
  have h' : ‖v‖^2 ≤ 32*(‖highModes L v‖^2 + ‖highModes L w‖^2) := by
    have h₁ : ‖v‖/4 ≤ ‖highModes L w‖ + ‖highModes L v‖ := by linarith
    linarith [pow_le_pow_left₀ (by positivity) h₁ 2,sq_nonneg (‖highModes L w‖ - ‖highModes L v‖)]
  linarith [mul_le_mul_of_nonneg_left h' hr]

end Pendulum.Spherical
