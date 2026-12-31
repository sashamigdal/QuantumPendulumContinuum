module

public import Spherical.BlockDrift
public import Spherical.SmallAngles

/-!
# Decay on the square root scale at the zero turning angle

Over m ≈ 1/√β steps the rotation test detects the accumulated field.
A uniform fraction of the squared norm must be lost in 2m steps.
Larger angles use the two-step bound.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap

theorem norm_gap_of_loss {K : ℝ} (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Op}, (∀ v : Modes, ‖X v‖^2 ≤
      ‖v‖^2/4 + K*(‖v‖^2-‖X v‖^2)) → ‖X‖ ≤ Real.exp (-c) := by
  let c := 1 / (4*(1+K))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨c,hc,?_⟩
  intro X h
  refine le_trans (b := 1-c) (opNorm_le_bound _ (by linarith) fun v => ?_)
    ((by ring : 1-c = -c+1).le.trans (Real.add_one_le_exp _))
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < 1+K by positivity)
  have he : (1+K)*(1-c)^2 ≥ K+1/4 := by
    have he : (1+K)*c = 1/4 := by unfold c; field_simp
    nlinarith only [he,show 0 ≤ (1+K)*c^2 by positivity]
  linarith only [h v,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

private theorem fast_single {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ {β b : ℝ} {m : ℕ}, 0 < β → β ≤ Real.pi/4 →
      a ≤ β*|b| → β*|b| ≤ A → 4 ≤ |(m:ℝ)*b| → 1 ≤ β*m^2 → β*m^2 ≤ 4 →
      ‖physicalStep β b ^ (2*m)‖ ≤ Real.exp (-c) := by
  obtain ⟨K,hK,hg⟩ := block_detection hA (by norm_num : (0:ℝ) < 4)
    (by positivity : (0:ℝ) < 1/a)
  obtain ⟨c,hc,hc'⟩ := norm_gap_of_loss hK
  refine ⟨c,hc,?_⟩
  intro β b m hd hu hb hb' hm hL hU
  have hm' : 0 < m := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hm
  have ht (v : Modes) := spinDrift_lower hm v
  apply hc'
  intro v
  obtain ⟨j,hj,hs⟩ := hg (P := 1) hd hu hb' hU hm' (fun w => by
    obtain ⟨g,θ,hθ,h⟩ := ht w
    refine ⟨g,θ,hθ.trans ?_,h⟩
    have hp : 0 < |(m:ℝ)*b| := by linarith
    rw [← one_div,div_le_iff₀ hp,abs_mul,Nat.abs_cast,one_div]
    have h₁ := mul_le_mul hb hL zero_le_one (by positivity)
    field_simp
    linarith only [h₁]) v
  change ‖(physicalStep β b ^ (j+m)) v‖^2 ≤ _ at hs
  exact (physical_decreasing β b v (by omega : j+m ≤ 2*m)).trans
    (hs.trans (by linarith only [sq_nonneg ‖v‖]))

theorem repeat_fast {X : Op} (hx : ‖X‖ ≤ 1) {c t : ℝ} {m : ℕ}
    (hc : 0 < c) (ht : 0 < t) (hm : 0 < m) (hs : m*t ≤ 4)
    (hg : ‖X^m‖ ≤ Real.exp (-c)) (j : ℕ) :
    ‖X^j‖ ≤ Real.exp c * Real.exp (-(c/4)*(j*t)) := by
  have he : X^j = (X^m)^(j/m) * X^(j%m) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (power_bound hx _)).trans
    ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hg _).trans ?_)))
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have hj : (j:ℝ) ≤ m*((↑(j/m:ℕ):ℝ)+1) := by
    exact_mod_cast (show j ≤ m*(j/m+1) by
      rw [mul_add,mul_one]; have := Nat.div_add_mod j m; have := Nat.mod_lt j hm; omega)
  have h : (j:ℝ)*t ≤ 4*((↑(j/m:ℕ):ℝ)+1) := by
    rw [mul_comm 4]
    have h' := mul_le_mul_of_nonneg_right hj ht.le
    rw [mul_right_comm (m:ℝ)] at h'
    exact h'.trans (by rw [mul_comm]; gcongr)
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem fast_block_decay {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {β b : ℝ}, 0 < β → β ≤ Real.pi/4 →
      a ≤ β*|b| → β*|b| ≤ A → ∀ j : ℕ,
      ‖(phase (2*b) * fullStep β)^j‖ ≤ C * Real.exp (-c*(j*Real.sqrt β)) := by
  obtain ⟨r,hr,hg⟩ := fast_single ha hA
  obtain ⟨s,hs,hf⟩ := small_pair_gap ha
  let c := min r (s*(a/4)^2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨Real.exp c,c/4,by positivity,by positivity,?_⟩
  intro β b hd hu hb hb' j
  have h₁ : β ≤ 1 := by linarith [Real.pi_le_four]
  have h₂ : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr h₁
  have hp := Real.sqrt_pos.mpr hd
  rcases le_or_gt (a/4) β with h | h
  · apply repeat_fast (physicalStep_unit _ _) hc hp (by decide : 0 < 2)
      (by push_cast; linarith)
    have ha' : a ≤ |b| := hb.trans (mul_le_of_le_one_left (abs_nonneg _) h₁)
    refine (hf hd hu ha').trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact (min_le_right _ _).trans (by gcongr)
  let m := ⌈1 / Real.sqrt β⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have h₃ : 1 ≤ (m:ℝ)*Real.sqrt β := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₄ : (m:ℝ)*Real.sqrt β ≤ 2 := by
    have h₅ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (by positivity : (0:ℝ) ≤ 1/Real.sqrt β)).le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h₅
    exact h₅.trans (by linarith)
  have hl : 1 ≤ β*(m:ℝ)^2 := by
    simpa only [mul_pow,Real.sq_sqrt hd.le,mul_comm ((m:ℝ)^2)] using one_le_pow₀ h₃ (n := 2)
  have hh : β*(m:ℝ)^2 ≤ 4 := by
    have h' := pow_le_pow_left₀ (by positivity) h₄ 2
    rw [mul_pow,Real.sq_sqrt hd.le,mul_comm] at h'
    linarith
  have h₅ : 4 ≤ |(m:ℝ)*b| := by
    rw [abs_mul,Nat.abs_cast]
    have h₆ : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (show 4 ≤ |b| by nlinarith).trans (le_mul_of_one_le_left (abs_nonneg _) h₆)
  refine repeat_fast (physicalStep_unit _ _) hc hp (by omega : 0 < 2*m)
    (by push_cast; linarith) ((hg hd hu hb hb' h₅ hl hh).trans
      (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))) j

end Pendulum.Spherical
