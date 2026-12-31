module

public import Sphere.Pair

/-!
# The two-step block against the free pair and against its generator

For P = (U T U⁻¹)(U⁻¹ T U) with U = exp(i b cos Θ/2) we prove
‖P − T²‖ ≤ c δ² (Supplement S38, Eq. (S38.22)) and, on vectors with two
orders of smoothness, P = T² − 2δ² V_b + O(δ⁴) with the potential
V_b = (b²/16) sin² Θ. The constants depend only on a bound for |b|.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical Set

/-- The potential (b²/16) sin² Θ in harmonic coordinates. -/
def Vp (b : ℝ) : Op := ((b ^ 2 / 16 : ℝ) : ℂ) • (1 - Jop * Jop)

/-- The scalar i b/2. -/
def zb (b : ℝ) : ℂ := Complex.I * ((b / 2 : ℝ) : ℂ)

theorem Xg_eq (b : ℝ) : Xg b = zb b • Jop := rfl

theorem zb_norm (b : ℝ) : ‖zb b‖ = |b| / 2 := by
  rw [zb, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (zero_lt_two' ℝ)]

theorem zb_neg (b : ℝ) : zb (-b) = -zb b := by
  unfold zb
  push_cast
  ring

theorem zb_sq (b : ℝ) : zb b * zb b = ((-(b ^ 2 / 4) : ℝ) : ℂ) := by
  unfold zb
  push_cast
  linear_combination ((b : ℂ) / 2) ^ 2 * Complex.I_sq

/-- The commutator of the generator of the half phase with the step. -/
def K1 (b δ : ℝ) : Op := zb b • Kc δ

/-- One half of the double commutator with the step. -/
def H2 (b δ : ℝ) : Op := ((-(b ^ 2 / 8) : ℝ) : ℂ) • JK δ

/-- The potential term 2δ² V_b of a pair of steps. -/
def Wv (b δ : ℝ) : Op := ((2 * δ ^ 2 : ℝ) : ℂ) • Vp b

/-- One step in the gauge of the field b. -/
def Fp (b δ : ℝ) : Op := U b * step δ * U (-b)

/-- The third-order remainder of the gauged step. -/
def rho (b δ : ℝ) : Op := Fp b δ - step δ - K1 b δ - H2 b δ

theorem K1_neg (b δ : ℝ) : K1 (-b) δ = -K1 b δ := by
  rw [K1, K1, zb_neg, neg_smul]

theorem H2_neg (b δ : ℝ) : H2 (-b) δ = H2 b δ := by
  rw [H2, H2, neg_sq]

theorem Fp_eq (b δ : ℝ) : Fp b δ = step δ + K1 b δ + H2 b δ + rho b δ := by
  unfold rho
  abel

theorem pairOp_eq (b δ : ℝ) : pairOp b δ = Fp b δ * Fp (-b) δ := by
  unfold pairOp Fp
  rw [neg_neg]

theorem Fp_eq_cj (b δ : ℝ) : Fp b δ = cj (Xg b) (step δ) 1 := by
  rw [cj, ← U_eq_ex, ← U_neg_eq_ex, Fp]

theorem X_comm_V (b b' : ℝ) : Xg b * Vp b' = Vp b' * Xg b := by
  unfold Vp
  rw [Xg_eq, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (zb b), mul_sub, sub_mul,
    mul_one, one_mul, mul_assoc]

theorem X_comm_Wv (b δ : ℝ) : Xg b * (-Wv b δ) = (-Wv b δ) * Xg b := by
  unfold Wv
  rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, X_comm_V]

theorem Wv_add (b δ : ℝ) :
    H2 b δ + H2 b δ + Wv b δ = ((-(b ^ 2 / 4) : ℝ) : ℂ) • EJ δ := by
  unfold H2 Wv Vp EJ
  generalize JK δ = P
  generalize (1 : Op) - Jop * Jop = Q
  push_cast
  module

/-- The constant of the third-order remainder. -/
def cR (B : ℝ) : ℝ := 208 * B ^ 2 * (Real.exp (B / 2 * 5) + 1)

theorem cR_nonneg (B : ℝ) : 0 ≤ cR B := by
  unfold cR
  positivity

/-- The constant of the operator estimate ‖P − T²‖ ≤ c δ². -/
def cPair (B : ℝ) : ℝ := 4 * B + 11 * B ^ 2 + 14 * B ^ 3 + 13 * B ^ 4

theorem cPair_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ cPair B := by
  unfold cPair
  positivity

/-- The constant of the second-order expansion of the block. -/
def cCons (B : ℝ) : ℝ :=
  8 * B + 6 * B ^ 2 + 11 * B ^ 2 + 208 * B ^ 2 + cR B + (11 * B ^ 3 + 2 * B * cR B) +
    7 / 4 * B ^ 2 * (2 + 2 * B + 11 / 2 * B ^ 2 + cR B) +
    cR B * (Real.exp (B / 2 * 5) * Real.exp (B / 2 * 5))

theorem cCons_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ cCons B := by
  have := cR_nonneg B
  unfold cCons
  positivity

section Range
variable {b B δ : ℝ} (hb : |b| ≤ B) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
include hb hδ hd

omit hδ hd in
theorem B_nonneg : 0 ≤ B := (abs_nonneg b).trans hb

omit hb in
theorem X_comm_step : Xg b * step δ - step δ * Xg b = K1 b δ := by
  rw [Xg_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, J_comm_step hδ hd, K1]

omit hb hδ hd in
theorem X_comm_K1 : Xg b * K1 b δ - K1 b δ * Xg b = H2 b δ + H2 b δ := by
  rw [Xg_eq, K1, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, zb_sq, H2, ← add_smul]
  congr 1
  push_cast
  ring

omit hb hδ hd in
theorem K1_comm_step :
    K1 b δ * step δ - step δ * K1 b δ = zb b • (Kc δ * step δ - step δ * Kc δ) := by
  rw [K1, smul_mul_assoc, mul_smul_comm, ← smul_sub]

omit hδ hd in
theorem zb_le : ‖zb b‖ ≤ B / 2 := by
  rw [zb_norm]
  linarith

theorem K1_norm : ‖K1 b δ‖ ≤ 2 * B * δ := by
  rw [K1, norm_smul]
  have h1 := zb_le hb
  have h2 := norm_Kc hδ hd
  nlinarith [norm_nonneg (zb b), norm_nonneg (Kc δ), B_nonneg hb]

theorem maps_K1_10 : Maps 1 0 (K1 b δ) (2 * B * δ ^ 2) := by
  have h := (maps_Kc_10 hδ hd).smul (zb b)
  refine h.mono ?_
  have h1 := zb_le hb
  nlinarith [norm_nonneg (zb b), sq_nonneg δ, B_nonneg hb]

theorem maps_K1_21 : Maps 2 1 (K1 b δ) (3 * B * δ ^ 2) := by
  have h := (maps_Kc_21 hδ hd).smul (zb b)
  refine h.mono ?_
  have h1 := zb_le hb
  nlinarith [norm_nonneg (zb b), sq_nonneg δ, B_nonneg hb]

theorem K1T_norm : ‖K1 b δ * step δ - step δ * K1 b δ‖ ≤ 4 * B * δ ^ 2 := by
  rw [K1_comm_step (b := b) (δ := δ), norm_smul]
  have h1 := zb_le hb
  have h2 := norm_KT hδ hd
  nlinarith [norm_nonneg (zb b), norm_nonneg (Kc δ * step δ - step δ * Kc δ),
    B_nonneg hb]

theorem maps_K1T : Maps 2 0 (K1 b δ * step δ - step δ * K1 b δ) (8 * B * δ ^ 4) := by
  rw [K1_comm_step (b := b) (δ := δ)]
  have h := (maps_KT hδ hd).smul (zb b)
  refine h.mono ?_
  have h1 := zb_le hb
  nlinarith [norm_nonneg (zb b), show (0 : ℝ) ≤ δ ^ 4 by positivity, B_nonneg hb]

omit hδ hd in
theorem b_sq_le : b ^ 2 ≤ B ^ 2 := by
  have := abs_le.mp hb
  nlinarith

theorem H2_norm : ‖H2 b δ‖ ≤ 7 / 4 * B ^ 2 * δ ^ 2 := by
  rw [H2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 8)]
  have h1 := b_sq_le hb
  have h2 := norm_JK hδ hd
  nlinarith [norm_nonneg (JK δ), sq_nonneg b, sq_nonneg δ]

theorem maps_H2 : Maps 2 2 (H2 b δ) (11 / 2 * B ^ 2 * δ ^ 2) := by
  have h := (maps_JK hδ hd).rsmul (-(b ^ 2 / 8))
  refine h.mono ?_
  rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 8)]
  have h1 := b_sq_le hb
  nlinarith [sq_nonneg b, sq_nonneg δ]

theorem maps_R : Maps 2 0 (H2 b δ + H2 b δ + Wv b δ) (208 * B ^ 2 * δ ^ 4) := by
  rw [Wv_add]
  have h := (maps_EJ hδ hd).rsmul (-(b ^ 2 / 4))
  refine h.mono ?_
  rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 4)]
  have h1 := b_sq_le hb
  nlinarith [sq_nonneg b, show (0 : ℝ) ≤ δ ^ 4 by positivity]

/-- The second-order remainder of the gauged step in operator norm. -/
theorem rho2_norm : ‖Fp b δ - step δ - K1 b δ‖ ≤ 7 / 2 * B ^ 2 * δ ^ 2 := by
  have h := cj_taylor2 (X := Xg b) (Y := step δ) (D := 1) (C := 7 / 2 * B ^ 2 * δ ^ 2) ?_
  · rwa [mul_one, ← Fp_eq_cj, X_comm_step (b := b) hδ hd] at h
  · intro σ _
    rw [mul_one, X_comm_step (b := b) hδ hd, X_comm_K1 (b := b) (δ := δ), cj]
    have h1 := ex_Xg_norm b σ
    have h2 := ex_Xg_norm b (-σ)
    have h3 := H2_norm hb hδ hd
    have h4 : ‖H2 b δ + H2 b δ‖ ≤ 7 / 2 * B ^ 2 * δ ^ 2 :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖ex (Xg b) σ * (H2 b δ + H2 b δ) * ex (Xg b) (-σ)‖
        ≤ ‖ex (Xg b) σ‖ * ‖H2 b δ + H2 b δ‖ * ‖ex (Xg b) (-σ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (7 / 2 * B ^ 2 * δ ^ 2) * 1 := by
          apply mul_le_mul (mul_le_mul h1 h4 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _)
          positivity
      _ = _ := by ring

/-- The third-order remainder on vectors with two orders of smoothness. -/
theorem maps_rho : Maps 2 0 (rho b δ) (cR B * δ ^ 4) := by
  have hR := maps_R hb hδ hd
  have hB := B_nonneg hb
  have hXm : ∀ σ : ℝ, σ ∈ Icc (0 : ℝ) 1 →
      ‖cj (Xg b) (H2 b δ + H2 b δ + Wv b δ) σ * Wn 2‖ ≤
        208 * B ^ 2 * δ ^ 4 * Real.exp (B / 2 * 5) := by
    intro σ hσ
    obtain ⟨X'', hx, ex''⟩ := maps_ex (maps_Xg 2 b) (-σ)
    have hx2 : ‖X''‖ ≤ Real.exp (B / 2 * 5) := by
      refine hx.trans (Real.exp_le_exp.mpr ?_)
      rw [abs_neg, abs_of_nonneg hσ.1]
      have : |b| / 2 * (2 ^ 2 + 1) * σ ≤ B / 2 * 5 * 1 := by
        apply mul_le_mul _ hσ.2 hσ.1 (by positivity)
        nlinarith [abs_nonneg b]
      linarith
    rw [cj, mul_assoc, ex'', ← mul_assoc, mul_assoc (ex (Xg b) σ)]
    calc ‖ex (Xg b) σ * ((H2 b δ + H2 b δ + Wv b δ) * Wn 2) * X''‖
        ≤ ‖ex (Xg b) σ‖ * ‖(H2 b δ + H2 b δ + Wv b δ) * Wn 2‖ * ‖X''‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (208 * B ^ 2 * δ ^ 4) * Real.exp (B / 2 * 5) := by
          apply mul_le_mul (mul_le_mul (ex_Xg_norm b σ) hR.norm_le (norm_nonneg _) zero_le_one)
            hx2 (norm_nonneg _)
          positivity
      _ = _ := by ring
  have hsplit : Xg b * (Xg b * step δ - step δ * Xg b) -
      (Xg b * step δ - step δ * Xg b) * Xg b =
        -Wv b δ + (H2 b δ + H2 b δ + Wv b δ) := by
    rw [X_comm_step (b := b) hδ hd, X_comm_K1 (b := b) (δ := δ)]
    abel
  have h := cj_taylor3 (X := Xg b) (Y := step δ) (D := Wn 2) hsplit (X_comm_Wv b δ) hXm
    hR.norm_le
  rw [X_comm_step (b := b) hδ hd, X_comm_K1 (b := b) (δ := δ), ← Fp_eq_cj] at h
  have e : (1 / 2 : ℝ) • (H2 b δ + H2 b δ) = H2 b δ := by
    rw [← two_smul ℝ (H2 b δ), smul_smul]
    norm_num
  rw [e] at h
  refine ⟨rho b δ * Wn 2, ?_, by rw [Wn_zero, one_mul]⟩
  refine h.trans (le_of_eq ?_)
  unfold cR
  ring

/-! ### The block against the free pair -/

/-- Supplement (S38.22) in harmonic coordinates, with a larger constant. -/
theorem pair_norm : ‖pairOp b δ - step δ ^ 2‖ ≤ cPair B * δ ^ 2 := by
  have hB := B_nonneg hb
  have hb' : |(-b)| ≤ B := by rwa [abs_neg]
  have hd1 := delta_le_one hd
  set T := step δ with hT
  set K := K1 b δ with hK
  set p := Fp b δ - T - K with hp
  set q := Fp (-b) δ - T + K with hq
  have hp1 : ‖p‖ ≤ 7 / 2 * B ^ 2 * δ ^ 2 := rho2_norm hb hδ hd
  have hq1 : ‖q‖ ≤ 7 / 2 * B ^ 2 * δ ^ 2 := by
    have := rho2_norm hb' hδ hd
    rwa [K1_neg, sub_neg_eq_add] at this
  have hT1 : ‖T‖ ≤ 1 := step_norm δ
  have hK1 : ‖K‖ ≤ 2 * B * δ := K1_norm hb hδ hd
  have hKT : ‖K * T - T * K‖ ≤ 4 * B * δ ^ 2 := K1T_norm hb hδ hd
  have e : pairOp b δ - T ^ 2 =
      (K * T - T * K) - K * K + T * q + p * T + K * q - p * K + p * q := by
    have e1 : Fp b δ = T + K + p := by rw [hp]; abel
    have e2 : Fp (-b) δ = T - K + q := by rw [hq]; abel
    rw [pairOp_eq, e1, e2, sq]
    simp only [mul_add, add_mul, mul_sub]
    abel
  rw [e]
  have n0 := norm_nonneg T
  have n1 := norm_nonneg K
  have n2 := norm_nonneg p
  have n3 := norm_nonneg q
  have hτ : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hτ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hd1
  have t1 : ‖K * K‖ ≤ (2 * B * δ) * (2 * B * δ) :=
    (norm_mul_le _ _).trans (mul_le_mul hK1 hK1 n1 (by positivity))
  have t2 : ‖T * q‖ ≤ 1 * (7 / 2 * B ^ 2 * δ ^ 2) :=
    (norm_mul_le _ _).trans (mul_le_mul hT1 hq1 n3 zero_le_one)
  have t3 : ‖p * T‖ ≤ (7 / 2 * B ^ 2 * δ ^ 2) * 1 :=
    (norm_mul_le _ _).trans (mul_le_mul hp1 hT1 n0 (by positivity))
  have t4 : ‖K * q‖ ≤ (2 * B * δ) * (7 / 2 * B ^ 2 * δ ^ 2) :=
    (norm_mul_le _ _).trans (mul_le_mul hK1 hq1 n3 (by positivity))
  have t5 : ‖p * K‖ ≤ (7 / 2 * B ^ 2 * δ ^ 2) * (2 * B * δ) :=
    (norm_mul_le _ _).trans (mul_le_mul hp1 hK1 n1 (by positivity))
  have t6 : ‖p * q‖ ≤ (7 / 2 * B ^ 2 * δ ^ 2) * (7 / 2 * B ^ 2 * δ ^ 2) :=
    (norm_mul_le _ _).trans (mul_le_mul hp1 hq1 n3 (by positivity))
  have tri : ‖(K * T - T * K) - K * K + T * q + p * T + K * q - p * K + p * q‖ ≤
      ‖K * T - T * K‖ + ‖K * K‖ + ‖T * q‖ + ‖p * T‖ + ‖K * q‖ + ‖p * K‖ + ‖p * q‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_sub_le _ _
  refine tri.trans ?_
  unfold cPair
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hB3 : 0 ≤ B ^ 3 := by positivity
  have hB4 : 0 ≤ B ^ 4 := by positivity
  have c1 : B ^ 3 * δ ^ 2 * δ ≤ B ^ 3 * δ ^ 2 := by
    nlinarith [mul_nonneg hB3 hτ]
  have c2 : B ^ 4 * (δ ^ 2 * δ ^ 2) ≤ B ^ 4 * δ ^ 2 := by
    nlinarith [mul_nonneg hB4 hτ]
  nlinarith

/-! ### The block against its generator -/

/-- On vectors with two orders of smoothness the block is T² − 2δ²V_b up to δ⁴. -/
theorem pair_cons : ‖(pairOp b δ - step δ ^ 2 + Wv b δ) * Wn 2‖ ≤ cCons B * δ ^ 4 := by
  have hB := B_nonneg hb
  have hb' : |(-b)| ≤ B := by rwa [abs_neg]
  have hd1 := delta_le_one hd
  have hτ : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hτ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hd1
  have h4 : (0 : ℝ) ≤ δ ^ 4 := by positivity
  have h42 : δ ^ 4 ≤ δ ^ 2 := by nlinarith
  have hcR := cR_nonneg B
  set T := step δ with hT
  set K := K1 b δ with hK
  set H := H2 b δ with hH
  set W := Wv b δ with hW
  set p := rho b δ with hp
  set q := rho (-b) δ with hq
  -- the two gauged steps
  have e1 : Fp b δ = T + K + H + p := Fp_eq b δ
  have e2 : Fp (-b) δ = T - K + H + q := by
    have := Fp_eq (-b) δ
    rwa [K1_neg, H2_neg, ← sub_eq_add_neg] at this
  -- the pieces
  have mT0 : Maps 0 0 T 1 := maps_step hδ hd 0
  have mT2 : Maps 2 2 T 1 := maps_step hδ hd 2
  have mK10 : Maps 1 0 K (2 * B * δ ^ 2) := maps_K1_10 hb hδ hd
  have mK20 : Maps 2 0 K (2 * B * δ ^ 2) := mK10.left 1
  have mK21 : Maps 2 1 K (3 * B * δ ^ 2) := maps_K1_21 hb hδ hd
  have mK00 : Maps 0 0 K (2 * B) :=
    ⟨K, (K1_norm hb hδ hd).trans (by nlinarith), by rw [Wn_zero, mul_one, one_mul]⟩
  have mH22 : Maps 2 2 H (11 / 2 * B ^ 2 * δ ^ 2) := maps_H2 hb hδ hd
  have mH20 : Maps 2 0 H (11 / 2 * B ^ 2 * δ ^ 2) := mH22.right 2
  have mH00 : Maps 0 0 H (7 / 4 * B ^ 2 * δ ^ 2) :=
    ⟨H, H2_norm hb hδ hd, by rw [Wn_zero, mul_one, one_mul]⟩
  have mp : Maps 2 0 p (cR B * δ ^ 4) := maps_rho hb hδ hd
  have mq : Maps 2 0 q (cR B * δ ^ 4) := maps_rho hb' hδ hd
  have mq' : Maps 2 0 q (cR B * δ ^ 2) :=
    mq.mono (mul_le_mul_of_nonneg_left h42 hcR)
  have mT1 : Maps 2 0 (T - 1) (2 * δ ^ 2) := maps_step_sub_one hδ hd
  have mR : Maps 2 0 (H + H + W) (208 * B ^ 2 * δ ^ 4) := maps_R hb hδ hd
  have mKT : Maps 2 0 (K * T - T * K) (8 * B * δ ^ 4) := maps_K1T hb hδ hd
  have mF : Maps 2 2 (Fp (-b) δ) (Real.exp (B / 2 * 5) * Real.exp (B / 2 * 5)) := by
    have hu1 := maps_U 2 (-b)
    have hu2 := maps_U 2 b
    have h := (hu1.mul mT2).mul hu2
    have eF : Fp (-b) δ = U (-b) * T * U b := by rw [Fp, neg_neg]
    rw [eF]
    refine h.mono ?_
    rw [abs_neg, mul_one]
    have he : Real.exp (|b| / 2 * (2 ^ 2 + 1)) ≤ Real.exp (B / 2 * 5) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg b])
    exact mul_le_mul he he (Real.exp_pos _).le (Real.exp_pos _).le
  have mF1 : Maps 2 0 (Fp (-b) δ - 1) ((2 + 2 * B + 11 / 2 * B ^ 2 + cR B) * δ ^ 2) := by
    have e : Fp (-b) δ - 1 = (T - 1) - K + H + q := by rw [e2]; abel
    rw [e]
    exact (((mT1.sub mK20).add mH20).add mq').mono (le_of_eq (by ring))
  -- the algebraic identity
  have e : pairOp b δ - T ^ 2 + W =
      (K * T - T * K) - K * K + (T - 1) * H + (H + H + W) + T * q + (K * H + K * q) +
        H * (Fp (-b) δ - 1) + p * Fp (-b) δ := by
    rw [pairOp_eq, e1, sq]
    generalize Fp (-b) δ = G at e2 ⊢
    subst e2
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [e]
  have total := (((((((mKT.sub (mK10.mul mK21)).add (mT1.mul mH22)).add mR).add
    (mT0.mul mq)).add ((mK20.mul mH22).add (mK00.mul mq))).add (mH00.mul mF1)).add
    (mp.mul mF))
  refine total.norm_le.trans (le_of_eq ?_)
  unfold cCons
  ring

end Range

end Pendulum.Sphere
