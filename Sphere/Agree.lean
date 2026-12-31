module

public import Sphere.Bridge
public import Spherical.Limit
public import Spherical.Rotor

/-!
# Agreement with the `Spherical` library

`Harmonic.lean` and the modules of `Sphere` define the operators of the model
for the comparison targets. The `Spherical` library defines the same matrices
for its own proof. This file proves that the two sets of definitions
coincide: the multiplication by cos Θ, the phases, the pairs, the heat
family, and the finite and limiting traces.

The heat family of `Harmonic.lean` is a strong limit of exponentials, and the
rotor of the library is a Dyson series. They are identified through the two
single-block limits, which concern the same products of pairs.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Pendulum.Sphere
open Pendulum.Spherical Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

/-! ### The matrices -/

theorem coeff_eq_a (i : ℕ) : Spherical.coeff i = a i := by
  unfold Spherical.coeff a aSq Spherical.magnetic deg
  congr 1
  ring

theorem lower_eq_Sd : Spherical.lower = Sd :=
  op_ext fun v i => by
    rw [Spherical.lower_apply, Sd_apply, coeff_eq_a]
    rfl

/-- The two matrices of cos Θ are the same operator. -/
theorem latitude_eq_Jop : Spherical.latitude = Jop := by
  rw [Spherical.latitude, Spherical.raise, lower_eq_Sd, Jop, S, add_comm]

theorem phase_eq_U (b : ℝ) : Spherical.phase b = U b := by
  have e : Spherical.scale b = Complex.I * ((b / 2 : ℝ) : ℂ) := by
    unfold Spherical.scale
    push_cast
    ring
  unfold Spherical.phase Spherical.generator U Xg
  rw [e, latitude_eq_Jop]

theorem pair_eq_pairOp (δ b : ℝ) : Spherical.pair δ b = pairOp b δ := by
  simp only [Spherical.pair, pairOp, phase_eq_U]

theorem potential_eq_neg_Vp (b : ℝ) : Spherical.potential b = -Vp b := by
  unfold Spherical.potential Vp
  rw [latitude_eq_Jop, ← neg_smul, pow_two]
  congr 1
  push_cast
  ring

/-! ### The trace pairing -/

theorem form_eq_trForm (A B : Op) : Spherical.form A B = trForm A B := by
  unfold Spherical.form trForm
  exact tsum_congr fun i => (coord_eq_inner _ _).symm

/-! ### The heat family -/

theorem col_le_hsNorm {A : Op} (hA : HS A) (i : ℕ) : ‖A (basis i)‖ ≤ hsNorm A := by
  have h : ‖A (basis i)‖ ^ 2 ≤ ∑' j, ‖A (basis j)‖ ^ 2 :=
    Summable.le_tsum hA i fun j _ => sq_nonneg _
  calc ‖A (basis i)‖ = Real.sqrt (‖A (basis i)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ hsNorm A := Real.sqrt_le_sqrt h

/-- Two bounded operators that agree on the harmonics are equal. -/
theorem op_ext_basis {A B : Op} (h : ∀ i, A (basis i) = B (basis i)) : A = B := by
  ext1 v
  have hv : HasSum (fun i => (lp.single 2 i (v i) : Modes)) v := lp.hasSum_single (by simp) v
  have e : ∀ i, (lp.single 2 i (v i) : Modes) = v i • basis i := by
    intro i
    rw [basis, ← lp.single_smul, smul_eq_mul, mul_one]
  have hA := A.hasSum hv
  have hB := B.hasSum hv
  simp only [e, map_smul, h] at hA
  simp only [e, map_smul] at hB
  exact hA.unique hB

/-- The step for which n + 1 pairs take the time t. -/
def stepSeq (t : ℝ) (n : ℕ) : ℝ := Real.sqrt (t / (2 * ((n : ℝ) + 1)))

theorem stepSeq_sq {t : ℝ} (ht : 0 < t) (n : ℕ) : stepSeq t n ^ 2 = t / (2 * ((n : ℝ) + 1)) :=
  Real.sq_sqrt (by positivity)

theorem stepSeq_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < stepSeq t n :=
  Real.sqrt_pos.mpr (by positivity)

theorem stepSeq_tendsto (t : ℝ) : Tendsto (stepSeq t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => t / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t / 2)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  exact h2

theorem stepSeq_clock {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) * stepSeq t n ^ 2)) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [stepSeq_sq ht]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The heat family of `Sphere.Heat` is the rotor of the `Spherical` library.
Both are limits of the same products of pairs. -/
theorem heat_eq_rotor (b : ℝ) {t : ℝ} (ht : 0 ≤ t) : heat b t = Spherical.rotor b t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [heat_zero]
    exact ContinuousLinearMap.ext fun x => (Spherical.rotor_initial b x).symm
  have hd := stepSeq_tendsto t
  have hp : ∀ᶠ n in atTop, 0 < stepSeq t n := Eventually.of_forall (stepSeq_pos ht)
  have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
  have clock := stepSeq_clock ht
  have mine := Pendulum.block_limit
    (sphereEstimates (P := fun n => pairOp b (stepSeq t n))
      (R := fun n => step (stepSeq t n) ^ 2) (r := fun n => n + 1) (δ := stepSeq t)
      (b := fun _ => b) (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      ht hp hd hb clock)
    ht hd hb clock
  have hrange : ∀ᶠ n in atTop, stepSeq t n ≤ Real.pi / 4 ∧ 4 ≤ n + 1 :=
    (hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity)).and
      ((eventually_ge_atTop 3).mono fun n hn => Nat.succ_le_succ hn)
  refine op_ext_basis fun i => ?_
  have key : Tendsto (fun n => (pairOp b (stepSeq t n) ^ (n + 1)) (basis i)) atTop
      (𝓝 (heat b t (basis i))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ mine
    filter_upwards [hrange] with n hn
    rw [← sub_apply]
    exact col_le_hsNorm
      (hs_sub (pair_pow_hs b (stepSeq_pos ht n) hn.1 hn.2).1 (heat_hs b ht).1) i
  have theirs := Spherical.pair_strong (r := fun n => n + 1) ht.le hd hp hb clock (basis i)
  simp only [pair_eq_pairOp] at theirs
  exact tendsto_nhds_unique key theirs

/-! ### The traces -/

theorem walkTrace_eq_sphericalTrace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) :
    walkTrace N m δ h n = Spherical.sphericalTrace N m δ h n := by
  simp only [walkTrace, Spherical.sphericalTrace, Spherical.fieldPair, gaugedPair, atJoin, pairs,
    decide_eq_true_eq, phase_eq_U, form_eq_trForm, pairOp, Pi.sub_apply]

theorem freeWalkTrace_eq_freeTrace (N m : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) :
    freeWalkTrace N m δ n =
      freeTrace Spherical.calculus N m (fun i => step (δ i)) n := by
  unfold freeWalkTrace freeTrace pairs
  exact (form_eq_trForm _ _).symm

theorem heatPair_eq_heatTrace {x : ℝ} (ξ h₀ : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    heatPair x ξ h₀ = heatTrace Spherical.calculus Spherical.rotor x ξ h₀ := by
  unfold heatPair heatTrace
  rw [heat_eq_rotor _ (mul_nonneg (sq_nonneg ξ) hx),
    heat_eq_rotor _ (mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr hy))]
  exact (form_eq_trForm _ _).symm

end Pendulum.Sphere

namespace Pendulum.Harmonic
open Pendulum.Sphere Filter Topology

/-- The matrix of cos Θ in the Challenge is the latitude operator of the
`Spherical` library. -/
theorem cosTheta_eq_latitude : cosTheta = Spherical.latitude := by
  rw [cosTheta_eq, latitude_eq_Jop]

/-- The phase of the Challenge is the phase of the `Spherical` library. -/
theorem phase_eq_phase (b : ℝ) : phase b = Spherical.phase b := by
  rw [phase_eq, phase_eq_U]

/-- The pair of the Challenge is the pair of the `Spherical` library. The
library lists the step first. -/
theorem pair_eq_pair (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    pair b δ = Spherical.pair δ b := by
  rw [pair_eq b hδ hd, pair_eq_pairOp]

/-- The potential of the Challenge is the positive operator V_b. The library
carries the sign of the generator. -/
theorem potential_eq_neg (b : ℝ) : potential b = -Spherical.potential b := by
  rw [potential_eq, potential_eq_neg_Vp, neg_neg]

/-- The heat family of the Challenge is the rotor of the `Spherical` library,
for every field and every time t ≥ 0. -/
theorem heat_eq_rotor (b : ℝ) {t : ℝ} (ht : 0 ≤ t) : heat b t = Spherical.rotor b t := by
  rw [heat_eq, Sphere.heat_eq_rotor b ht]

/-- The trace pairing of the Challenge is the pairing of the library. -/
theorem trace2_eq_form (A B : Modes →L[ℂ] Modes) : trace2 A B = Spherical.form A B :=
  (form_eq_trForm A B).symm

/-- The finite trace of the Challenge is the trace of the library. -/
theorem walkTrace_eq_sphericalTrace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ)
    (hδ : 0 < δ n) (hd : δ n ≤ Real.pi / 4) :
    walkTrace N m δ h n = Spherical.sphericalTrace N m δ h n := by
  rw [← Sphere.walkTrace_eq_sphericalTrace]
  simp only [walkTrace, Sphere.walkTrace, fun b => pair_eq b hδ hd, phase_eq, step_eq hδ hd]
  rfl

/-- The free trace of the Challenge is the free trace of the library. -/
theorem freeWalkTrace_eq_freeTrace (N m : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (hδ : 0 < δ n) (hd : δ n ≤ Real.pi / 4) :
    freeWalkTrace N m δ n =
      freeTrace Spherical.calculus N m (fun i => Spherical.step (δ i)) n := by
  rw [← Sphere.freeWalkTrace_eq_freeTrace]
  simp only [freeWalkTrace, Sphere.freeWalkTrace, step_eq hδ hd]
  rfl

/-- The limiting pairing of the Challenge is the heat trace of the library. -/
theorem heatPair_eq_heatTrace {x : ℝ} (ξ h₀ : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    heatPair x ξ h₀ = heatTrace Spherical.calculus Spherical.rotor x ξ h₀ := by
  rw [← Sphere.heatPair_eq_heatTrace ξ h₀ hx hy]
  simp only [heatPair, Sphere.heatPair, heat_eq]
  rfl

end Pendulum.Harmonic
end
