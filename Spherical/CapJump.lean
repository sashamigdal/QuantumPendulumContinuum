module

public import Spherical.CapMask
public import Spherical.PhaseJump
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Transverse phase detection outside the polar caps

Subtract the phases at two opposite tilts to remove the polar term.
The remaining phase is linear in a uniform parameter t. Averaging
1 − cos(t S) detects every frequency of magnitude at least two,
regardless of its size. This avoids any upper bound on the field
and allows the tilt to be as small as β √k.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Set PhaseJump

namespace CapJump

private def probe (S t : ℝ) := 1 - Real.cos (t*S)

private theorem probe_integral {S : ℝ} (hs : 2 ≤ |S|) :
    1/2 ≤ ∫ t in Icc (0:ℝ) 1, probe S t := by
  have hp : 0 < |S| := by linarith
  have hn : S ≠ 0 := abs_pos.mp hp
  have hc : Continuous (fun t => Real.cos (t*S)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  unfold probe
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_right Real.cos hn,
    integral_cos,zero_mul,one_mul,Real.sin_zero,sub_zero,sub_zero,one_smul,smul_eq_mul]
  have h : |S⁻¹ * Real.sin S| ≤ 1/2 := by
    rw [abs_mul,abs_inv,one_div]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hs)
  linarith only [(le_abs_self _).trans h]

private theorem probe_nonneg (S : ℝ) : 0 ≤ ∫ t in Icc (0:ℝ) 1, probe S t :=
  integral_nonneg fun _ => sub_nonneg.mpr (Real.cos_le_one _)

private theorem probe_jump (u : ℝ) (x y z : Point) (S t : ℝ)
    (he : u*(height x-height y) = t*S) :
    probe S t ≤ ‖phaseFun (2*u) x - phaseFun (2*u) z‖^2 +
      ‖phaseFun (2*u) y - phaseFun (2*u) z‖^2 := by
  have h (w : Point) : phaseFun (2*u) w = Complex.exp ((↑(u*height w):ℂ) * Complex.I) := by
    rw [phaseFun_apply,scale]
    push_cast
    congr 1
    ring
  have hd : ‖phaseFun (2*u) x - phaseFun (2*u) y‖^2 = 2 * probe S t := by
    have hx : phaseFun (2*u) x = Complex.exp ((↑(t*S):ℂ)*Complex.I) * phaseFun (2*u) y := by
      rw [h,h,← he,← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [hx,← sub_one_mul,norm_mul,h,Complex.norm_exp_ofReal_mul_I,mul_one,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,map_one,mul_one,Complex.exp_ofReal_mul_I_re]
    unfold probe
    ring
  have ht := norm_sub_le_norm_sub_add_norm_sub (phaseFun (2*u) x) (phaseFun (2*u) z)
    (phaseFun (2*u) y)
  rw [norm_sub_rev (phaseFun (2*u) z)] at ht
  linarith only [hd,pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (‖phaseFun (2*u) x - phaseFun (2*u) z‖ - ‖phaseFun (2*u) y - phaseFun (2*u) z‖)]

private theorem tilt {β t : ℝ} {k : ℕ} (hβ : 0 < β) (hk : β * Real.sqrt k ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ θ : ℝ, θ^2 ≤ β^2*k ∧ Real.sin θ = t*(β*Real.sqrt k)/2 := by
  let u := t*(β*Real.sqrt k)/2
  have hu : 0 ≤ u := by have := ht.1; unfold u; positivity
  have hv := (mul_le_of_le_one_left (by positivity : 0 ≤ β * Real.sqrt k) ht.2)
  have hc := Real.sin_arcsin (by linarith : -1 ≤ u)
    (by unfold u; linarith only [hv,hk] : u ≤ 1)
  have ht' := Real.arcsin_nonneg.mpr hu
  have hl := Real.mul_le_sin ht' (Real.arcsin_le_pi_div_two _)
  rw [hc] at hl
  have he : 1/2 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  have h : Real.arcsin u ≤ β*Real.sqrt k := by
    unfold u at *
    linarith only [hv,hl,mul_le_mul_of_nonneg_right he ht']
  refine ⟨_,(pow_le_pow_left₀ ht' h 2).trans_eq ?_,hc⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]

private def frequency (β b : ℝ) (k : ℕ) (x : Point) (i : Fin 3) : ℝ :=
  (β*b)*k*Real.sqrt k*x.val i

private theorem cap_detect {a β b : ℝ} {k : ℕ} (_ha : 0 < a) (hβ : 0 < β)
    (hb : a ≤ β * |b|) (x : Point) :
    ‖mask a k x‖^2/2 ≤
      (∫ t in Icc (0:ℝ) 1, probe (frequency β b k x 1) t) +
      (∫ t in Icc (0:ℝ) 1, probe (frequency β b k x 2) t) := by
  have h (i : Fin 3) (hi : 2 ≤ a*k*Real.sqrt k * |x.val i|) :
      ‖mask a k x‖^2/2 ≤ ∫ t in Icc (0:ℝ) 1, probe (frequency β b k x i) t := by
    refine le_trans ?_ (probe_integral ?_)
    · have h := pow_le_pow_left₀ (norm_nonneg _) (mask_unit a k x) 2
      linarith only [h]
    · simp only [frequency,abs_mul,abs_of_pos hβ,Nat.abs_cast,abs_of_nonneg (Real.sqrt_nonneg _)]
      refine hi.trans ?_
      gcongr
  by_cases hr : a*k*Real.sqrt k*max |x.val 1| |x.val 2| ≤ 2
  · rw [mask_eq_zero hr,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact add_nonneg (probe_nonneg _) (probe_nonneg _)
  rcases le_total |x.val 1| |x.val 2| with h₁ | h₂
  · rw [max_eq_right h₁] at hr
    exact (h 2 (le_of_not_ge hr)).trans (le_add_of_nonneg_left (probe_nonneg _))
  · rw [max_eq_left h₂] at hr
    exact (h 1 (le_of_not_ge hr)).trans (le_add_of_nonneg_right (probe_nonneg _))

private theorem probe_comparison {β b t : ℝ} {k : ℕ} (hβ : 0 < β)
    (hk : β * Real.sqrt k ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ β^2 * k ∧ ∀ x : Point,
      probe (frequency β b k x i) t ≤ jump (k*b) g θ x + jump (k*b) g (-θ) x := by
  obtain ⟨θ,hθ,hs⟩ := tilt hβ hk ht
  rcases hi with rfl|rfl
  · refine ⟨second,θ,hθ,fun x => probe_jump _ _ _ _ _ _ ?_⟩
    rw [rot_second,rot_second,Real.sin_neg,Real.cos_neg,hs,frequency]
    ring
  · refine ⟨PhaseJump.first,-θ,by rwa [neg_sq],fun x => probe_jump _ _ _ _ _ _ ?_⟩
    rw [neg_neg,rot_first,rot_first,Real.sin_neg,Real.cos_neg,hs,frequency]
    ring

private theorem probe_estimate {β b M : ℝ} {k : ℕ} (hβ : 0 < β)
    (hk : β * Real.sqrt k ≤ 1) (f : C(Point,ℂ))
    (h : ∀ (g : Frame) (θ : ℝ), θ^2 ≤ β^2 * k →
      spinJump (k*b) (transformC f) g θ ≤ M)
    (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    (∫ x, (∫ t in Icc (0:ℝ) 1, probe (frequency β b k x i) t) * ‖f x‖^2 ∂uniform) ≤ 2 * M := by
  let F (t : ℝ) (x : Point) := probe (frequency β b k x i) t * ‖f x‖^2
  have hF : Continuous (Function.uncurry F) := by
    unfold F probe frequency Function.uncurry
    fun_prop
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Icc (0:ℝ) 1)).prod uniform) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hf]
  have hb' (g : Frame) (θ : ℝ) (hθ : θ^2 ≤ β^2 * k) :
      (∫ x, jump (k*b) g θ x * ‖f x‖^2 ∂uniform) ≤ M := by
    rw [← spin_jump_eq]
    exact h g _ hθ
  refine le_trans (b := ∫ _t in Icc (0:ℝ) 1, 2*M) ?_ (by
    rw [setIntegral_const,Real.volume_real_Icc]; norm_num)
  apply integral_mono_ae hf.integral_prod_left (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨g,θ,hθ,hj⟩ := probe_comparison (b := b) hβ hk ht i hi
  have hgi (θ : ℝ) : Integrable (fun x => jump (k*b) g θ x * ‖f x‖^2) uniform :=
    Continuous.integrable_of_hasCompactSupport (by unfold jump; fun_prop) (.of_compactSpace _)
  refine le_trans (b := ∫ x, jump (k*b) g θ x * ‖f x‖^2 +
      jump (k*b) g (-θ) x * ‖f x‖^2 ∂uniform) ?_ ?_
  · refine integral_mono ?_ ((hgi _).add (hgi _)) ?_
    · exact Continuous.integrable_of_hasCompactSupport
        (by unfold Function.uncurry F probe frequency; fun_prop) (.of_compactSpace _)
    · intro x
      dsimp only
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hj x) (sq_nonneg ‖f x‖)
  · rw [integral_add (hgi _) (hgi _),two_mul]
    exact add_le_add (hb' _ _ hθ) (hb' _ _ (by rwa [neg_sq]))

private theorem cap_integral {a β b M : ℝ} {k : ℕ} (ha : 0 < a) (hβ : 0 < β)
    (hb : a ≤ β * |b|) (hk : β * Real.sqrt k ≤ 1) (f : C(Point,ℂ))
    (h : ∀ (g : Frame) (θ : ℝ), θ^2 ≤ β^2 * k →
      spinJump (k*b) (transformC f) g θ ≤ M) :
    ‖(Weight.ofC (mask a k)).matrix (transformC f)‖^2 ≤ 8*M := by
  let G (i : Fin 3) (x : Point) := (∫ t in Icc (0:ℝ) 1, probe (frequency β b k x i) t) * ‖f x‖^2
  have hG (i : Fin 3) : Integrable (G i) uniform := by
    have hf : Integrable (fun p : ℝ × Point => probe (frequency β b k p.2 i) p.1 * ‖f p.2‖^2)
        ((volume.restrict (Icc (0:ℝ) 1)).prod uniform) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
        (by unfold probe frequency; fun_prop)
    unfold G
    simp_rw [← integral_mul_const]
    exact hf.integral_prod_right
  have he : (Weight.ofC (mask a k)).matrix (transformC f) = transformC (mask a k * f) :=
    Weight.matrix_ofC _ _
  rw [he,transformC_norm_sq,show 8*M = ((2*M)+(2*M))*2 by ring,← div_le_iff₀ (by norm_num : 0 < (2:ℝ)),
    ← integral_div]
  refine le_trans (b := ∫ x, G 1 x + G 2 x ∂uniform) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) ((hG _).add (hG _)) ?_
    filter_upwards with x
    rw [mul_apply,norm_mul,mul_pow,mul_div_right_comm]
    unfold G
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (cap_detect ha hβ hb x) (sq_nonneg _)
  · rw [integral_add (hG _) (hG _)]
    exact add_le_add (probe_estimate hβ hk f h _ (Or.inl rfl))
      (probe_estimate hβ hk f h _ (Or.inr rfl))

private theorem approx_jump (b : ℝ) (v w : Modes) (g : Frame) (θ : ℝ) :
    spinJump b w g θ ≤ 2 * spinJump b v g θ + 8 * ‖w-v‖^2 := by
  let J (u : Modes) := spin (rot g (-θ)) (phase (2*b) u) - phase (2*b) (spin (rot g (-θ)) u)
  have he : J w = J v + J (w-v) := by
    unfold J
    rw [map_sub,map_sub,map_sub,map_sub]
    abel
  have hn : ‖J (w-v)‖ ≤ 2*‖w-v‖ := by
    unfold J
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map,two_mul ‖w-v‖]
    exact add_le_add (contraction (phase_norm _).le _)
      ((contraction (phase_norm _).le _).trans_eq (LinearIsometry.norm_map (spin (rot g (-θ))) (w-v)))
  change ‖J w‖^2 ≤ 2*‖J v‖^2 + _
  have h := (norm_add_le (J v) (J (w-v))).trans (add_le_add le_rfl hn)
  rw [← he] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖J v‖-2*‖w-v‖)]

end CapJump
open CapJump

/-- A small rotation detects the transverse part of a phase accumulated
over k steps. The same mask works for every admissible angle and field. -/
theorem cap_spin_loss {a β b : ℝ} {k : ℕ} (ha : 0 < a) (hβ : 0 < β)
    (hb : a ≤ β * |b|) (hk : β * Real.sqrt k ≤ 1) (v : Modes) :
    ∃ (g : Frame) (θ : ℝ), θ^2 ≤ β^2 * k ∧
      (1/10000:ℝ)*‖(Weight.ofC (mask a k)).matrix v‖^2 ≤
      ‖spin (g⁻¹ * turnFrame (Circle.exp θ) * g) (phase (2*(k*b)) v) -
        phase (2*(k*b)) (spin (g⁻¹ * turnFrame (Circle.exp θ) * g) v)‖^2 := by
  let P := (Weight.ofC (mask a k)).matrix
  let M := 1/10000 * ‖P v‖^2
  by_contra! h
  have hm (g : Frame) (θ : ℝ) (hθ : θ^2 ≤ β^2 * k) : spinJump (k*b) v g θ < M :=
    h g (-θ) (by rwa [neg_sq])
  have hP (w : Modes) : ‖P w‖^2 ≤ 8 * (2*M + 8*‖w-v‖^2) := by
    induction w using transformC_dense.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih f =>
      refine cap_integral ha hβ hb hk _ ?_
      intro g θ hθ
      exact (approx_jump _ v _ g θ).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hm g θ hθ).le (by norm_num)) le_rfl)
  have hp : 0 < M :=
    (sq_nonneg _).trans_lt (hm 1 0 (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity))
  have h' := hP v
  rw [sub_self,norm_zero] at h'
  unfold M at hp h'
  linarith only [hp,h']

end Pendulum.Spherical
