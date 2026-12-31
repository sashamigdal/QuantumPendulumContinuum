module

public import Spherical.Rotor

/-!
# Differentiating the paired step in its polar field

The second variation, divided by the square of the angle, is bounded
uniformly in the real field. Integrating it once gives the first
variation. Integrating again over an arbitrarily small field increment
gives convergence of the divided differences even when that increment
is much smaller than the angular mesh.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

private theorem integral_strong {F : ℕ → ℝ → Op} {V : Op}
    (hf : ∀ n, Continuous (F n))
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Set.Ioc (0:ℝ) 1, ‖F n s‖ ≤ C)
    (ht : ∀ s : ℝ, Strong (fun n => F n s) V) :
    Strong (fun n => ∫ s in (0:ℝ)..1, F n s) V := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨⟨C, ?_⟩, fun v => ?_⟩
  · filter_upwards [hC] with n hn
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F n) (C := C) (a := 0) (b := 1) (by rw [Set.uIoc_of_le zero_le_one]; exact hn)
  · have he (n : ℕ) : (∫ s in (0:ℝ)..1, F n s) v = ∫ s in (0:ℝ)..1, F n s v :=
      ((ContinuousLinearMap.apply ℂ Modes v).intervalIntegral_comp_comm
        ((hf n).intervalIntegrable 0 1)).symm
    have hh : (∫ _s in (0:ℝ)..1, V v) = V v := by simp
    simp_rw [he]
    rw [← hh]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖v‖) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) (Eventually.of_forall fun s => (ht s).point v)
    · exact .of_forall fun n => ((hf n).clm_apply continuous_const).aestronglyMeasurable
    · filter_upwards [hC] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (F n s).le_of_opNorm_le (hn s hs) v

private theorem scaled_rotate (Y A : Op) (s : ℝ) :
    rotate Y A s = rotate (s • Y) A 1 := by simp [rotate, smul_neg]

private theorem moving_rotation {A : ℕ → Op} {W : Op} {s : ℕ → ℝ} {s₀ : ℝ} {Y : Op}
    (ha : Strong A W) (hs : Tendsto s atTop (𝓝 s₀)) (hy : Commute Y W) :
    Strong (fun n => rotate Y (A n) (s n)) W := by
  have h := ha.rotated (hs.smul_const Y) 1
  rw [rotate_fixed (hy.smul_left s₀)] at h
  simp_rw [scaled_rotate Y]
  exact h

variable {δ b c : ℕ → ℝ} {b₀ : ℝ}

private theorem curv_limit (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Strong (fun n => ((δ n)^2)⁻¹ • curvature (generator 1) (step (δ n)) (b n))
      ((4:ℝ) • potential 1) := by
  have h₀ : Strong (fun n => step (δ n)) 1 :=
    ⟨⟨1, (step_mark δ hd).bound⟩, (step_mark δ hd).strong⟩
  have h₁ := first_strong hd hp (tendsto_const_nhds (x := 1))
  have h₂ := second_strong hd hp (tendsto_const_nhds (x := 1))
  have h := (potential_commute 1).smul_right (2:ℝ)
  have hx := (moving_rotation h₁ hb (Commute.zero_right (generator 1))).mul
    (moving_rotation h₁.neg hb (show Commute (-generator 1) (-0:Op) by simp))
  have hh := (((moving_rotation h₂ hb h).mul
    (moving_rotation h₀ hb (Commute.one_right (-generator 1)))).add hx).add
      (hx.add ((moving_rotation h₀ hb (Commute.one_right (generator 1))).mul
        (moving_rotation h₂ hb h.neg_left)))
  simp only [rescale_curvature]
  simpa only [neg_zero, mul_one, one_mul, zero_mul, zero_add, add_zero, ← add_smul,
    show (2:ℝ)+2 = 4 by norm_num] using hh

private theorem line_integral {F G : ℝ → Op} (hd : ∀ x : ℝ, HasDerivAt F (G x) x)
    (hc : Continuous G) (a b : ℝ) :
    F (a+b) - F a = b • ∫ u in (0:ℝ)..1, G (a+b*u) := by
  have hh (u : ℝ) : HasDerivAt (fun x : ℝ => F (a+b*x)) (b • G (a+b*u)) u := by
    have h : HasDerivAt (fun x : ℝ => a+b*x) b u := by
      simpa using ((hasDerivAt_id' u).const_mul b).const_add a
    exact (hd _).scomp u h
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hh u) (((continuous_const (y := b)).smul
      (hc.comp ((continuous_const (y := a)).add ((continuous_const (y := b)).mul continuous_id)))).intervalIntegrable _ _)]
  simp

def variationRate (d t : ℝ) : Op :=
  (2*d^2)⁻¹ • variation (generator 1) (step d) t

private theorem variationRate_eq (d t : ℝ) :
    variationRate d t = (1/2:ℝ) • ((d^2)⁻¹ • bracket (bracket (generator 1) (step d)) (step d)
      + t • ∫ u in (0:ℝ)..1, (d^2)⁻¹ • curvature (generator 1) (step d) (t*u)) := by
  have he := line_integral (variation_deriv (generator 1) (step d))
    (curvature_cont _ _) 0 t
  simp only [zero_add, variation_zero] at he
  rw [variationRate, sub_eq_iff_eq_add.mp he, add_comm, mul_inv, ← one_div (2:ℝ),
    mul_smul, smul_add, smul_comm _ t, intervalIntegral.integral_smul]

private theorem curv_bound (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s, ‖((δ n)^2)⁻¹ • curvature (generator 1) (step (δ n)) s‖ ≤ C :=
  curvature_uniform (fun _ => gen_skew 1) (fun _ => step_norm _)
    (first_strong hd hp tendsto_const_nhds) (second_strong hd hp tendsto_const_nhds)

def fieldPotential (b : ℝ) : Op := (2*b) • potential 1

private theorem variationRate_limit (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Strong (fun n => variationRate (δ n) (b n)) (fieldPotential b₀) := by
  obtain ⟨C,hC⟩ := curv_bound hd hp
  have h := integral_strong
    (F := fun n u => ((δ n)^2)⁻¹ • curvature (generator 1) (step (δ n)) (b n*u))
    (fun n => (continuous_const (y := ((δ n)^2)⁻¹)).smul
      ((curvature_cont (generator 1) (step (δ n))).comp ((continuous_const (y := b n)).mul continuous_id)))
    ⟨C, hC.mono fun _ h s _ => h _⟩ (fun s => curv_limit hd hp (hb.mul_const s))
  have hm := mixed_strong hd hp (tendsto_const_nhds (x := 1))
  have hh := (hm.add (h.smul hb.ofReal)).smul (tendsto_const_nhds (x := ((1/2:ℝ):ℂ)))
  simp only [Complex.coe_smul, zero_add] at hh
  rw [smul_smul b₀, smul_smul, show (1/2:ℝ) * (b₀*4) = 2*b₀ by ring] at hh
  simp_rw [variationRate_eq]
  exact hh

private theorem variationRate_bound (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) (hc : Tendsto c atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Set.Ioc (0:ℝ) 1,
      ‖variationRate (δ n) (b n + c n*s)‖ ≤ C := by
  obtain ⟨C,hC⟩ := curv_bound hd hp
  obtain ⟨B,hB⟩ := (mixed_strong hd hp (tendsto_const_nhds (x := 1))).bound
  refine ⟨‖(1/2:ℝ)‖ * (B + (‖b₀‖ + 2) * C), ?_⟩
  filter_upwards [hC,hB,hb.norm.eventually_le_const (by linarith : ‖b₀‖ < ‖b₀‖ + 1),
    hc.norm.eventually_le_const (by norm_num : ‖(0:ℝ)‖ < 1)] with n h₁ h₂ h₃ h₄ s hs
  let z := b n + c n * s
  have hz : ‖z‖ ≤ ‖b₀‖ + 2 := by
    have hs' : ‖s‖ ≤ 1 := by rw [Real.norm_of_nonneg hs.1.le]; exact hs.2
    have hm : ‖c n*s‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hs').trans h₄
    linarith [norm_add_le (b n) (c n*s)]
  rw [variationRate_eq, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add h₂ ?_)
  rw [norm_smul]
  refine mul_le_mul hz ?_ (norm_nonneg _) (by positivity)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => ((δ n)^2)⁻¹ • curvature (generator 1) (step (δ n)) (z*u))
    (C := C) (a := 0) (b := 1) (fun _ _ => h₁ _)

private theorem pair_one_path (d t : ℝ) :
    pair d t = path (generator 1) (step d) t := by
  have h : generator t = t • generator 1 := by
    rw [generator, generator, ← Complex.coe_smul, smul_smul]
    congr 1
    simp [scale]
    ring
  rw [pair_path, h, path, path, ← smul_neg, ← scaled_rotate, ← scaled_rotate]

theorem pair_field_deriv (d b : ℝ) :
    HasDerivAt (pair d) (variation (generator 1) (step d) b) b := by
  rw [show pair d = path (generator 1) (step d) by funext t; exact pair_one_path _ _]
  exact path_deriv _ _ _

private theorem variation_cont (d : ℝ) : Continuous (variation (generator 1) (step d)) :=
  continuous_iff_continuousAt.mpr fun _ => (variation_deriv _ _ _).continuousAt

/-- The field derivative averaged over an interval of length c, per unit of pair time. -/
def pairSlope (d b c : ℝ) : Op :=
  ∫ u in (0:ℝ)..1, variationRate d (b+c*u)

theorem pairSlope_eq {d : ℝ} (hd : 0 < d) (b c : ℝ) :
    pair d (b+c) = pair d b + (c * (2*d^2)) • pairSlope d b c := by
  have he := line_integral (pair_field_deriv d) (variation_cont d) b c
  rw [pairSlope, mul_smul]
  simp only [variationRate, intervalIntegral.integral_smul,
    smul_inv_smul₀ (show 2*d^2 ≠ 0 by positivity)]
  rw [← he, add_sub_cancel]

/-- No relation between the angular mesh and the size of the field
increment is required. In particular the increment may vanish. -/
theorem pairSlope_strong (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) (hc : Tendsto c atTop (𝓝 0)) :
    Strong (fun n => pairSlope (δ n) (b n) (c n)) (fieldPotential b₀) := by
  refine integral_strong (F := fun n u => variationRate (δ n) (b n+c n*u)) ?_
    (variationRate_bound hd hp hb hc) ?_
  · intro n
    exact (continuous_const (y := (2 * (δ n)^2)⁻¹)).smul ((variation_cont _).comp
      ((continuous_const (y := b n)).add ((continuous_const (y := c n)).mul continuous_id)))
  · intro u
    exact variationRate_limit hd hp (by simpa using hb.add (hc.mul_const u))

end Pendulum.Spherical
