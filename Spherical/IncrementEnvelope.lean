module

public import Spherical.OutgoingEnvelope
public import Spherical.CurlEnvelope

/-!
# Uniform estimate for the antisymmetric increment

Exchange the two marks in one of the outgoing integrals, reversing
the sign of the field. Both orders have the same integrable majorant.
The proof includes adjacent marks in either order.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset

theorem increment_envelope {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N m : ℕ} {δ : ℝ}
      (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N),
      64 ≤ N → Even N → 0 < m → m < N → 0 < δ → δ ≤ Real.pi/4 →
      (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (incrementWeight m (Real.pi-δ))‖ ≤
        C * Real.exp (-c*(N*δ^2)) * (1+1/Real.sqrt (min ((m:ℝ)/N) (1-(m:ℝ)/N))) *
          (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  have hH := abs_pos.mpr hh
  obtain ⟨C,c,hC,hc,hg⟩ := edge_bound hH
  obtain ⟨L,hL,hout⟩ := outgoing_envelope hH
  refine ⟨2*L*C,c,by positivity,hc,?_⟩
  intro N m δ hb hs hN he hm hn hd hu
  have hg' := hg hb hs hN he hd hu
  have h₁ := hout hb hs hN hm hn hd hu (rfl : |h| = |h|) hg'
  have h₂ := hout hb hs hN (by omega : 0 < N-m) (by omega) hd hu (abs_neg h) hg'
  dsimp only at h₁ h₂
  rw [Nat.sub_sub_self hn.le,neg_neg,edgeGain_flip hm hn] at h₂
  rw [increment_integral _ _ _ _ he hm hn,sum_sub_distrib,norm_mul,norm_mul,
    separationSign_eq,norm_pow,norm_pow,norm_neg,norm_one,one_pow,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (radius_unit hd hu))).trans (norm_sub_le _ _))
    (Nat.cast_nonneg _)) ?_
  rw [mul_add]
  refine (add_le_add h₂ h₁).trans_eq ?_
  unfold edgeGain
  ring

end Pendulum.Spherical
