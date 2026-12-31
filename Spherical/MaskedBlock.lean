module

public import Spherical.LipschitzArc
public import Spherical.CapJump

/-!
# Uniform contraction outside two small caps

At tiny angles the phase need only be detected where a transverse
coordinate is large enough. A Lipschitz cutoff selects these points.
Transporting it over at most k steps costs at most a β k² in norm.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap

theorem masked_block_decay {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ {β b : ℝ} {k : ℕ}, 0 < β → β ≤ Real.pi/4 →
      a ≤ β*|b| → β*|b| ≤ A → 0 < k → β*k^2 ≤ d →
      ‖(Weight.ofC (mask a k)).matrix * physicalStep β b ^ (2*k)‖ ≤ Real.exp (-c) := by
  obtain ⟨K,hK,hg⟩ := block_detection hA zero_lt_one zero_lt_one
  obtain ⟨c,hc,hc'⟩ := norm_gap_of_loss (by positivity : 0 < 2*K)
  refine ⟨min 1 (1/(4*a)),c,by positivity,hc,?_⟩
  intro β b k hd hu hb hb' hk hsmall
  obtain ⟨hm,hl⟩ := le_min_iff.mp hsmall
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : β * Real.sqrt k ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hd.le).trans hm
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [one_le_pow₀ hk' (n := 2),sq_nonneg ((k:ℝ)^2-1)]⟩
  let S := physicalStep β b
  let P := (Weight.ofC (mask a k)).matrix
  apply hc'
  intro v
  obtain ⟨j,hj,hs⟩ := hg (P := P) hd hu hb' hm hk (fun w => by
    obtain ⟨g,θ,hθ,h⟩ := cap_spin_loss ha hd hb hp w
    exact ⟨g,θ,by rwa [one_mul],h.trans (spinDrift_comm g θ _ w)⟩) v
  let w := (S^(j+k)) v
  have hw : ‖w‖ ≤ ‖v‖ := contraction (physicalPower_unit _ _ _) _
  have he : (S^(k-j)) w = (S^(2*k)) v := by
    unfold w
    rw [← mul_apply_eq_comp,← pow_add,show k-j+(j+k) = 2*k by omega]
  have hh : ‖S^(k-j) * P - P * S^(k-j)‖ ≤ 1/4 := by
    refine (phase_arc_commutator ⟨hd,by linarith [Real.pi_pos]⟩ b (k-j) (mask a k)
      (by positivity) (mask_lipschitz ha k)).trans ?_
    calc
      _ ≤ β*Real.sqrt k * (a*k*Real.sqrt k) := by gcongr; omega
      _ = a * (β*k^2) := by
        linear_combination a*β*k * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
      _ ≤ 1/4 := by rw [le_div_iff₀ (by positivity)] at hl; linarith
  have ht := (S^(k-j) * P - P * S^(k-j)).le_of_opNorm_le hh w
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,he,norm_sub_rev] at ht
  have h₁ : ‖P ((S^(2*k)) v)‖ ≤ 1/4*‖v‖ + ‖P w‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (ht.trans (by gcongr))
      (contraction (physicalPower_unit _ _ _) _))
  have h₂ := mask_contraction a k ((S^(2*k)) v)
  change ‖P w‖^2 ≤ ‖v‖^2/16 + K*(‖v‖^2-‖(S^(2*k)) v‖^2) at hs
  change ‖P ((S^(2*k)) v)‖^2 ≤ ‖v‖^2/4 + 2*K*(‖v‖^2-‖P ((S^(2*k)) v)‖^2)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hK.le
  change K*‖P ((S^(2*k)) v)‖^2 ≤ _ at h₃
  linarith only [h₃,hs,sq_nonneg (1/4*‖v‖-‖P w‖)]

end Pendulum.Spherical
