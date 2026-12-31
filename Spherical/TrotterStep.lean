module

public import Spherical.Rotor
public import Spherical.PhaseFunction

/-!
# The heat step with the potential sampled at the initial point

The multiplier acts by exp(−s V) on the sphere. Its derivative at zero
in operator norm is the bounded perturbation in the Dyson expansion.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology NormedSpace MeasureTheory

/-- The weight of a time interval of length s with the potential frozen at x. -/
def killing (b s : ℝ) : C(Point,ℂ) :=
  ⟨fun x => (Real.exp (-s*(b^2/16)*(1-height x^2)) : ℂ), by fun_prop⟩

theorem killing_apply (b s : ℝ) (x : Point) :
    killing b s x = (Real.exp (-s*(b^2/16)*(1-height x^2)) : ℂ) := rfl

theorem killing_bound (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : Point) : ‖killing b s x‖ ≤ 1 := by
  rw [killing_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_one_iff]
  have h : 0 ≤ 1-height x^2 := by nlinarith [height_horizontal_sq x, sq_nonneg ‖horizontal x‖]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity)) h

/-- Matrix corresponding to one weighted transition of spherical Brownian motion. -/
def pairHeat (b s : ℝ) : Op := (Weight.ofC (killing b s)).matrix * heatOp s

theorem killing_norm (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(Weight.ofC (killing b s)).matrix‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  obtain ⟨f,rfl⟩ := fourier.surjective v
  rw [Weight.matrix_apply, fourier.norm_map, fourier.norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(Weight.ofC (killing b s)).multiplier_ae f] with x h
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right (killing_bound b hs x) (norm_nonneg _)

theorem pairHeat_norm (b : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖pairHeat b s‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (killing_norm b hs)).trans
    (heatOp_norm s))

private def killGen (b : ℝ) : C(Point,ℂ) := (-(b:ℂ)^2 / 16) • (1 - Zfun^2)

private theorem transform_killGen (b : ℝ) (f : C(Point,ℂ)) :
    transformC (killGen b * f) = potential b (transformC f) := by
  unfold killGen potential
  rw [smul_mul_assoc, map_smul, sub_mul, one_mul, map_sub, pow_two Zfun, mul_assoc]
  change _ • (_ - fourier (includeC (Zfun * (Zfun * f)))) = _
  rw [fourier_height, fourier_height, pow_two latitude]
  rfl

local instance trotterOpRat : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
local instance trotterFunRat : NormedAlgebra ℚ C(Point,ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ C(Point,ℂ)

private theorem kill_exp (b s : ℝ) : killing b s = exp (s • killGen b) := by
  ext x
  rw [killing_apply, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  have h := map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (show Continuous (fun f : C(Point,ℂ) => f x) by fun_prop) (s • killGen b)
  refine Eq.trans ?_ h.symm
  congr 1
  change _ = s • ((-(b:ℂ)^2 / 16) * (1 - (height x:ℂ)^2))
  rw [Complex.real_smul]
  push_cast
  ring

private theorem transform_kill_pow (b s : ℝ) (f : C(Point,ℂ)) (n : ℕ) :
    transformC ((s • killGen b)^n * f) = ((s • potential b) ^ n) (transformC f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, smul_mul_assoc, transformC.map_smul_of_tower,
      transform_killGen, ih, pow_succ']
    rfl

theorem killing_matrix (b s : ℝ) :
    (Weight.ofC (killing b s)).matrix = exp (s • potential b) := by
  apply matrix_ext
  intro i
  let f := mode i
  let R : C(Point,ℂ) →L[ℂ] Modes := transformC.comp (ContinuousLinearMap.mul ℂ _ f)
  let E : Op →L[ℂ] Modes := ContinuousLinearMap.apply ℂ Modes (transformC f)
  have hR := R.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (s • killGen b))
  have hE := E.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (s • potential b))
  have eq (n : ℕ) : R ((n.factorial : ℂ)⁻¹ • (s • killGen b)^n) =
      E ((n.factorial : ℂ)⁻¹ • (s • potential b)^n) := by
    rw [map_smul, map_smul]
    congr 1
    change transformC (f * _) = _
    rw [mul_comm, transform_kill_pow]
    rfl
  rw [← fourier_mode i, Weight.matrix_ofC, kill_exp, mul_comm]
  exact (hR.congr_fun (fun n => (eq n).symm)).unique hE

/-- Scaled defect relative to the free heat step. -/
def heatDefect (b s : ℝ) : Op := (s⁻¹ • (exp (s • potential b) - 1)) * heatOp s

theorem heat_decompose (b : ℝ) {s : ℝ} (hs : 0 < s) :
    pairHeat b s = heatOp s + s • heatDefect b s := by
  rw [pairHeat, killing_matrix, heatDefect, smul_mul_assoc,
    smul_inv_smul₀ hs.ne', sub_mul, one_mul, add_sub_cancel]

theorem heatDefect_strong (b : ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < s n) :
    Strong (fun n => heatDefect b (s n)) (potential b) := by
  have h := hasDerivAt_exp_smul_const (potential b) (0:ℝ)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  simp only [zero_smul, exp_zero, one_mul, zero_add] at h
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,hp.mono fun _ hn => hn.ne'⟩
  have t : Strong (fun n => heatOp (s n)) 1 := by
    refine ⟨⟨1, .of_forall fun _ => heatOp_norm _⟩, fun v => ?_⟩
    have e := ((heatOp_strong v).tendsto 0).comp hs
    rw [heatOp_initial_eq] at e
    exact e
  have e := (Strong.of_norm (h.comp hs')).mul t
  rw [mul_one] at e
  exact e

end Pendulum.Spherical
