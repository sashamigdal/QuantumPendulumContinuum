module

public import Spherical.Strong
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The normalized second variation

We integrate the exact second derivative, with weight 1-s, in the strong
operator topology. The mixed first variation and both products of first
commutators tend to zero. The two second commutators give the potential.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

theorem Strong.add {A B : ℕ → Op} {V W : Op} (h : Strong A V) (g : Strong B W) :
    Strong (fun n => A n + B n) (V + W) := by
  obtain ⟨C,hc⟩ := h.bound
  obtain ⟨D,hd⟩ := g.bound
  refine ⟨⟨C+D, ?_⟩, fun v => (h.point v).add (g.point v)⟩
  filter_upwards [hc, hd] with n hn hm
  exact (norm_add_le _ _).trans (add_le_add hn hm)

theorem Strong.neg {A : ℕ → Op} {V : Op} (h : Strong A V) :
    Strong (fun n => -A n) (-V) := by
  obtain ⟨C,hc⟩ := h.bound
  exact ⟨⟨C, by simpa only [norm_neg] using hc⟩, fun v => (h.point v).neg⟩

theorem weighted_integral (F : ℕ → ℝ → Op) (V : Op)
    (hc : ∀ n, Continuous (F n))
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s, ‖F n s‖ ≤ C)
    (hl : ∀ s, Strong (fun n => F n s) V) :
    Strong (fun n => ∫ s : ℝ in 0..1, (1-s) • F n s) ((1/2 : ℝ) • V) := by
  obtain ⟨C,hC⟩ := hb
  have hbound : ∀ᶠ n in atTop, ∀ s ∈ Set.Ioc (0:ℝ) 1, ‖(1-s) • F n s‖ ≤ C := by
    filter_upwards [hC] with n hn
    intro s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1.le)).trans (hn _)
  refine ⟨⟨C, ?_⟩, fun x => ?_⟩
  · filter_upwards [hbound] with n hn
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => (1-s) • F n s)
      (a := 0) (b := 1) (C := C) (by rw [Set.uIoc_of_le zero_le_one]; exact hn)
  · have he : (∫ s : ℝ in 0..1, (1-s)) = 1/2 := by
      have h (s : ℝ) : HasDerivAt (fun u : ℝ => u - u*u/2) (1-s) s := by
        convert (hasDerivAt_id' s).sub (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const 2)
          using 1
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    have app (n : ℕ) :
        (∫ s : ℝ in 0..1, (1-s) • F n s) x = ∫ s : ℝ in 0..1, (1-s) • F n s x :=
      ((ContinuousLinearMap.apply ℂ Modes x).intervalIntegral_comp_comm
        (((continuous_const.sub continuous_id).smul (hc n)).intervalIntegrable 0 1)).symm
    simp_rw [app]
    change Tendsto _ _ (𝓝 ((1/2 : ℝ) • V x))
    rw [← he, ← intervalIntegral.integral_smul_const]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖x‖)
    · exact Eventually.of_forall fun n =>
        ((continuous_const.sub continuous_id).smul
          ((hc n).clm_apply continuous_const)).aestronglyMeasurable
    · filter_upwards [hbound] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ((1-s) • F n s).le_of_opNorm_le (hn s hs) x
    · exact integrableOn_const
    · exact Eventually.of_forall fun s => ((hl s).point x).const_smul (1-s)

theorem rotate_smul (Y A : Op) (s c : ℝ) :
    rotate Y (c • A) s = c • rotate Y A s := by
  rw [rotate, rotate, mul_smul_comm, smul_mul_assoc]

theorem rescale_curvature (Y A : Op) (s d : ℝ) :
    (d^2)⁻¹ • curvature Y A s =
      rotate Y ((d^2)⁻¹ • bracket Y (bracket Y A)) s * rotate (-Y) A s +
        rotate Y (d⁻¹ • bracket Y A) s * rotate (-Y) (-(d⁻¹ • bracket Y A)) s +
      (rotate Y (d⁻¹ • bracket Y A) s * rotate (-Y) (-(d⁻¹ • bracket Y A)) s +
        rotate Y A s * rotate (-Y) ((d^2)⁻¹ • bracket Y (bracket Y A)) s) := by
  unfold curvature
  rw [neg_double, neg_bracket, ← smul_neg]
  simp only [rotate_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, inv_pow, smul_add]

variable {Y A : ℕ → Op} {Z W : Op} {δ : ℕ → ℝ}

theorem curvature_strong (hy : Tendsto Y atTop (𝓝 Z)) (ha : Strong A 1)
    (hf : Strong (fun n => (δ n)⁻¹ • bracket (Y n) (A n)) 0)
    (hd : Strong (fun n => ((δ n)^2)⁻¹ • bracket (Y n) (bracket (Y n) (A n))) W)
    (hw : Commute Z W) (s : ℝ) :
    Strong (fun n => ((δ n)^2)⁻¹ • curvature (Y n) (A n) s) (W+W) := by
  have c := (hf.rotated hy s).mul (hf.neg.rotated hy.neg s)
  have h := (((hd.rotated hy s).mul (ha.rotated hy.neg s)).add c).add
    (c.add ((ha.rotated hy s).mul (hd.rotated hy.neg s)))
  simp only [rescale_curvature]
  simpa only [neg_zero, rotate_fixed hw, rotate_fixed hw.neg_left,
    rotate_fixed (Commute.one_right _), rotate_fixed (Commute.zero_right _),
    mul_one, one_mul, zero_mul, add_zero, zero_add] using h

end Pendulum.Spherical
