module

public import Spherical.Wedge
public import Spherical.TraceEnvelope

/-!
# Cancellation in the product of the two uncentered curls

Each antisymmetric insertion gives a factor δ² in Hilbert–Schmidt
norm after a long arc. The odd spare step is a contraction.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

private def tailPhase (m : ℕ) (δ a : ℝ) : Op :=
  phase (-a) * physicalStep (Real.pi-δ) a ^ ((m-2)%2)

private def symScaled (m : ℕ) (δ a : ℝ) (e : Point) :=
  phase a * (markedPair δ a e * pair δ a ^ ((m-2)/2)) * tailPhase m δ a

private theorem symArc_eq (m : ℕ) (δ a : ℝ) (e : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    symArc m (Real.pi-δ) a e = -(δ^2) • symScaled m δ a e := by
  have H : physicalStep (Real.pi-δ) a ^ (m-2) =
      physicalStep (Real.pi-δ) a ^ (2*((m-2)/2)) * physicalStep (Real.pi-δ) a ^ ((m-2)%2) := by
    rw [← pow_add, Nat.div_add_mod]
  have h : phase (-a) * phase a = 1 := by simpa using phase_cancel (-a)
  rw [symArc,physical_increment _ _ _ hd,H,physical_even _ _ _ hd,smul_mul_assoc,
    symScaled,tailPhase]
  simp only [mul_assoc, ← mul_assoc (phase (-a)) (phase a), h, one_mul]

private def wedgeScaled (m : ℕ) (δ a : ℝ) (e f : Point) :=
  coordOp e * symScaled m δ a f - coordOp f * symScaled m δ a e

private theorem wedge_scaled (m : ℕ) (δ a : ℝ) (e f : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    wedgeArc m (Real.pi-δ) a (coordFun e) (coordFun f) = -(δ^2) • wedgeScaled m δ a e f := by
  rw [wedgeArc_eq,symArc_eq _ _ _ _ hd,symArc_eq _ _ _ _ hd, mul_smul_comm, mul_smul_comm,
    ← smul_sub, wedgeScaled]

variable {δ a : ℕ → ℝ} {m : ℕ → ℕ} {t a₀ : ℝ}

private theorem symScaled_bound (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (ha : Tendsto a atTop (𝓝 a₀))
    (hm : Tendsto (fun n => m n/2) atTop atTop)
    (hr : Tendsto (fun n => 2 * (((m n/2:ℕ):ℝ)*(δ n)^2)) atTop (𝓝 t)) (e f : Point) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      HS (coordOp e * symScaled (m n) (δ n) (a n) f) ∧
      hsNorm (coordOp e * symScaled (m n) (δ n) (a n) f) ≤ M := by
  have hr' : Tendsto (fun n => 2 * ((((m n-2)/2:ℕ):ℝ)*(δ n)^2)) atTop (𝓝 t) := by
    have h := hr.sub ((hd.pow 2).const_mul 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
    rw [show (m n-2)/2 = m n/2-1 by omega, Nat.cast_sub hn, Nat.cast_one]
    ring
  obtain ⟨_,_,_,_,M,hM⟩ := markedPair_limit ht hd hp ha hr' f
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  have h₁ : ‖tailPhase (m n) (δ n) (a n)‖ ≤ 1 :=
    product_unit (phase_norm _).le (power_bound (product_unit (phase_norm _).le (fullStep_norm _)) _)
  have hl := hn.1.left (phase (a n))
  have hy := hl.right (tailPhase (m n) (δ n) (a n))
  refine ⟨hy.left _, (hy.leftBound _).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (coordOp_norm e)).trans ((hl.rightBound _).trans ((mul_le_of_le_one_right
      (Real.sqrt_nonneg _) h₁).trans ((hn.1.leftBound _).trans ?_))))⟩
  rw [phase_norm,one_mul]
  exact hn.2

private theorem wedgeScaled_bound (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (ha : Tendsto a atTop (𝓝 a₀))
    (hm : Tendsto (fun n => m n/2) atTop atTop)
    (hr : Tendsto (fun n => 2 * (((m n/2:ℕ):ℝ)*(δ n)^2)) atTop (𝓝 t)) (e f : Point) :
    ∃ M : ℝ, ∀ᶠ n in atTop, HS (wedgeScaled (m n) (δ n) (a n) e f) ∧
      hsNorm (wedgeScaled (m n) (δ n) (a n) e f) ≤ M := by
  obtain ⟨M,hM⟩ := symScaled_bound ht hd hp ha hm hr e f
  obtain ⟨L,hL⟩ := symScaled_bound ht hd hp ha hm hr f e
  refine ⟨M+L,?_⟩
  filter_upwards [hM,hL] with n h k
  have hs := h.1.sub_estimate k.1
  exact ⟨hs.1,hs.2.trans (add_le_add h.2 k.2)⟩

theorem wedge_trace_bound {N : ℕ → ℕ} {b : ℕ → ℝ} {ξ x b₀ : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n:ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (e f : Point) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ‖form
      (wedgeArc (m n) (Real.pi-δ n) (a n) (coordFun e) (coordFun f))
      (wedgeArc (N n-m n) (Real.pi-δ n) (b n) (coordFun e) (coordFun f))‖ ≤ M*(δ n)^4 := by
  have hle := (marks_interior hN hx hy hm).mono fun _ h => h.2.le
  have hm' := complement_fraction hN hle hm
  have hy' := sub_pos.mpr hy
  obtain ⟨hd,hk,ht⟩ := arc_scaling hN hx hξ hm hs
  obtain ⟨_,hj,hu⟩ := arc_scaling hN hy' hξ hm' hs
  have hp := (hs.eventually_const_lt hξ).mono fun _ h => pos_of_mul_pos_right h (Real.sqrt_nonneg _)
  obtain ⟨M,hM⟩ := wedgeScaled_bound (by positivity) hd hp ha hk ht e f
  obtain ⟨L,hL⟩ := wedgeScaled_bound (by positivity) hd hp hb hj hu e f
  refine ⟨M*L,?_⟩
  filter_upwards [hM,hL,hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n h k hn hd'
  rw [wedge_scaled _ _ _ _ _ ⟨hn,hd'⟩, wedge_scaled _ _ _ _ _ ⟨hn,hd'⟩]
  have he (A B : Op) (r : ℝ) : form (r • A) (r • B) = (r:ℂ) * ((r:ℂ) * form A B) := by
    simp only [← Complex.coe_smul]
    simp only [form,smul_apply,map_smul,inner_smul_right,tsum_mul_left]
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have hz := (h.1.schwarz k.1).trans (mul_le_mul h.2 k.2 (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h.2))
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ (δ n)^4 by positivity)]

end Pendulum.Spherical
