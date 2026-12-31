module

public import Spherical.Calculus
public import Spherical.Defect
public import Spherical.Variations
public import Spherical.DysonOperator

/-!
# The continuum limit on a single arc, with no operator hypotheses

We work on the full spherical-harmonic coefficient space. The exact step
is diagonal with Legendre multipliers, and the cosine multiplier has its
two Jacobi coefficients. The heat operator is constructed by the Dyson
expansion with the bounded perturbation −b²(1−Z²)/16 of the free generator.

The strong limit is proved by summing the discrete perturbation series.
Consequently the earlier trace argument can be applied without assuming
a local error estimate along an externally given heat orbit.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- The two-step operator with opposite half phases. -/
def pair (δ b : ℝ) : Op :=
  (phase b * step δ * phase (-b)) * (phase (-b) * step δ * phase b)

/-- The difference from the free pair divided by the time of two steps. -/
def quotient (δ b : ℝ) : Op := (2 * δ^2)⁻¹ • (pair δ b - step δ ^ 2)

/-- The spherical rotor in harmonic coordinates. -/
def rotor (b t : ℝ) : Op := dysonOp (potential b) t

theorem rotor_zero {t : ℝ} (ht : 0 < t) : rotor 0 t = heatOp t := by
  rw [rotor, show potential 0 = 0 by simp [potential], dysonOp_zero ht.le]

theorem pair_path (δ b : ℝ) : pair δ b = path (generator b) (step δ) 1 := by
  simp only [pair, phase, phase_neg, path, rotate, one_smul, neg_neg]

theorem pair_norm (δ b : ℝ) : ‖pair δ b‖ ≤ 1 := by
  rw [pair_path, path]
  have h := gen_skew b
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((rotate_norm h _ _).trans (step_norm δ))).trans
    ((rotate_norm ((skewAdjoint Op).neg_mem h) _ _).trans (step_norm δ)))

theorem pair_decompose {δ : ℝ} (h : 0 < δ) (b : ℝ) :
    pair δ b = step δ ^ 2 + (2 * δ^2) • quotient δ b := by
  rw [quotient, smul_inv_smul₀ (by positivity : (2:ℝ) * δ^2 ≠ 0), add_sub_cancel]

variable {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}

/-- Strong convergence on every vector, together with a uniform operator
bound for the scaled difference. The limit has the negative sign of the
potential in the heat generator. -/
theorem quotient_limit (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Strong (fun n => quotient (δ n) (b n)) (potential b₀) := by
  have hg : Tendsto (fun n => generator (b n)) atTop (𝓝 (generator b₀)) :=
    ((hb.ofReal.div_const 2).mul_const Complex.I).smul_const latitude
  have ht : Strong (fun n => step (δ n)) 1 :=
    ⟨⟨1, (step_mark δ hd).bound⟩, (step_mark δ hd).strong⟩
  have h := defect_strong hg (fun n => gen_skew _) ht (fun n => step_norm _)
    (first_strong hd hp hb) (second_strong hd hp hb) (mixed_strong hd hp hb)
    ((potential_commute _).smul_right (2:ℝ))
  rw [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul] at h
  simp only [quotient, pair_path]
  exact h

theorem pair_strong (ht : 0 ≤ t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) (v : Modes) :
    Tendsto (fun n => (pair (δ n) (b n) ^ r n) v) atTop (𝓝 (rotor b₀ t v)) := by
  have h := quotient_limit hd hp hb
  obtain ⟨C, hC⟩ := h.bound
  exact dysonOp_strong hd hp (Eventually.of_forall fun n => pair_norm (δ n) (b n))
    hC (hp.mono fun n hn => pair_decompose hn (b n)) h.point ht
    (r := r) (clock.congr' (Eventually.of_forall fun n => by ring)) v

theorem pair_smooth (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (b : ℕ → ℝ)
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
      HS (pair (δ n) (b n) ^ j) ∧ hsNorm (pair (δ n) (b n) ^ j) ≤ smoothingBound t :=
  arc_smoothing ht hd hp clock (U := fun n => phase (b n)) (V := fun n => phase (-b n))
    (Eventually.of_forall fun _ => (phase_norm _).le)
    (Eventually.of_forall fun _ => (phase_norm _).le)

/-- A uniform eventual coefficient in the pair comparison. -/
theorem comparison (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop,
      ‖pair (δ n) (b n) - step (δ n)^2‖ ≤ c * (δ n)^2 := by
  obtain ⟨C,hC⟩ := (quotient_limit hd hp hb).bound
  refine ⟨2*|C|, by positivity, ?_⟩
  filter_upwards [hC, hp] with n hn hn'
  rw [pair_decompose hn', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (hn.trans (le_abs_self C)) (sq_nonneg (δ n))]

/-- The long-arc argument needs strong convergence on each basis vector.
Use the discrete orbit itself as comparison, with endpoint proved above. -/
def rotorArc (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) : Arc calculus where
  P n := pair (δ n) (b n)
  R n := step (δ n) ^ 2
  r := r
  τ n := (δ n)^2
  K := rotor b₀ t
  a := t/4
  b := t
  c := (comparison hd hp hb).choose
  g := gap
  M := smoothingBound t
  ha := by positivity
  hc := (comparison hd hp hb).choose_spec.1
  hg := gap_pos
  hM := (smoothingBound_pos ht).le
  large := pairs_grow ht hd clock
  scale := by
    filter_upwards [clock.eventually_const_le (show t/2 < t by linarith),
      clock.eventually_le_const (show t < 2*t by linarith)] with n h₁ h₂
    exact ⟨sq_nonneg _, by linarith, by linarith⟩
  pair := (comparison hd hp hb).choose_spec.2.mono fun n hn =>
    ⟨pair_norm _ _, power_bound (step_norm _) _, hn⟩
  free := step_free δ hd hp
  smoothing := pair_smooth ht hd hp b clock
  heat := (strong_hs ((pair_smooth ht hd hp b clock).mono fun n hn => hn (r n) (by omega))
    (pair_strong ht.le hd hp hb clock)).1
  test i :=
    { v n j := (pair (δ n) (b n) ^ j) (basis i)
      d _ := 0
      initial _ := by rw [pow_zero]; rfl
      localError := Eventually.of_forall fun n j _ => by
        rw [pow_succ', mul_apply_eq_comp, sub_self, norm_zero]
      small := by simp
      endTime := pair_strong ht.le hd hp hb clock _ }

/-- The single-arc Hilbert–Schmidt limit of Theorem S38.5. -/
theorem block_limit (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    Tendsto (fun n => hsNorm (pair (δ n) (b n) ^ r n - rotor b₀ t)) atTop (𝓝 0) :=
  Pendulum.block (rotorArc ht hd hp hb clock)

end Pendulum.Spherical
