module

public import Spherical.ContactIntegral
public import Spherical.MeanSquare

/-!
# Removing the contact remainder at the scale of the numerator

A second moment suffices to treat all terms in the residual, with
a bound independent of the marks, field, and direction.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

theorem contact_remainder_limit {N m : ℕ → ℕ} {β : ℕ → ℝ} {ξ : ℝ}
    (hb : ∀ n, 0 < β n ∧ β n < Real.pi) (h6 : ∀ n, 6 ≤ N n)
    (he : ∀ᶠ n in atTop, Even (N n)) (hN : Tendsto N atTop atTop)
    (hm : ∀ᶠ n in atTop, m n ≤ N n) (hξ : 0 < ξ)
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi - β n)) atTop (𝓝 ξ))
    (h : ℕ → ℝ) (e : ℕ → Point) :
    Tendsto (fun n => (N n:ℂ) *
      (weightedVertex (m n) (β n) (h n) (e n) (hb n) (h6 n) (pairWeight (m n) (β n)) -
       weightedVertex (m n) (β n) (h n) (e n) (hb n) (h6 n) (leadingWeight (m n) (β n))))
      atTop (𝓝 0) := by
  have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hd : Tendsto (fun n => Real.pi-β n) atTop (𝓝 0) := by
    refine (hs.div_atTop (Real.tendsto_sqrt_atTop.comp hN')).congr' ?_
    filter_upwards [hs.eventually_const_lt hξ] with n hn
    exact mul_div_cancel_left₀ _ (left_ne_zero_of_mul hn.ne')
  have hβ : Tendsto β atTop (𝓝 Real.pi) := by simpa using hd.const_sub Real.pi
  have hc := contactScale_limit.comp hβ
  have ht : Tendsto (fun n => N n * (Real.pi-β n)^2) atTop (𝓝 (ξ^2)) := by
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)] using hs.pow 2
  let a := ξ^2/2
  let t := ξ^2+1
  have ha : 0 < a := by unfold a; positivity
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨C,_,hC⟩ := polygonMean_sq_bound ha ht'
  have H := ((hc.add (hN'.const_div_atTop 1)).const_mul 16).mul_const (1+42/(gap*a)+C)
  rw [add_zero, mul_zero, zero_mul] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [he,hm, hN.eventually (eventually_ge_atTop 32),
    hc.eventually_le_const zero_lt_one, hd.eventually_le_const (by positivity : 0 < Real.pi/4),
    ht.eventually_const_le (show a < ξ^2 by unfold a; nlinarith),
    ht.eventually_le_const (show ξ^2 < t by unfold t; linarith)] with n hev hmn hn hs' hu hl hr
  have hδ := source_angle (hb n)
  have hp : 0 < N n := by omega
  refine (contact_integral_bound (hb n) (h6 n) hmn hs' _ _).trans ?_
  have hn₁ := contactScale_nonneg (β n)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (show 0 ≤ 16*(contactScale (β n) + 1/(N n:ℝ)) by positivity)
  · have H' := fullStep_trace_upper hδ.1 hu (by omega : 8 ≤ N n) hev
    rw [sub_sub_cancel, ← closedPathMeasure_trace _ (hb n) _ (h6 n), Complex.ofReal_re] at H'
    exact H'.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos gap_pos ha) (mul_le_mul_of_nonneg_left hl gap_pos.le)))
  · have H' := hC (h6 n) hδ hn hev hu hl hr
    simp only [sub_sub_cancel] at H'
    rwa [mul_comm, ← le_div_iff₀ (by positivity)]

end Pendulum.Spherical
