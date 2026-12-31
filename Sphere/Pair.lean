module

public import Sphere.Gauge

/-!
# Commutators of cos Θ with the free step

With T = T_δ the free step and J the operator of cos Θ we compute
[J,T], [[J,T],T] and [J,[J,T]] in terms of the raising and lowering
parts and of the differences of the Legendre multipliers. The last one
equals (δ²/2)(1 − J²) up to an operator of order δ⁴ on smooth vectors,
which is the potential sin² Θ of the pendulum.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical

variable {δ : ℝ}

theorem dgd_neg {f : ℕ → ℝ} (hf : BddR f) : -dgd f = dgd fun l => -f l := by
  have h := dgd_smul (-1) hf
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, neg_mul, one_mul] at h
  exact h

theorem dgd_const (c : ℝ) : dgd (fun _ => c) = (c : ℂ) • (1 : Op) := by
  rw [← dgd_one, dgd_smul c (BddR.const 1)]
  exact dgd_congr fun l => by ring

section Range
variable (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
include hδ hd

theorem dp_bddR : BddR (dp δ) := ⟨2 * δ, dp_abs_le hδ hd⟩

theorem ep_bddR : BddR (ep δ) := ⟨2 * δ ^ 2, ep_abs_le hδ hd⟩

theorem dp_sq_bddR : BddR fun l => dp δ l ^ 2 :=
  ⟨(2 * δ) ^ 2, fun l => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (dp_abs_le hδ hd l) 2⟩

theorem step_apply' (v : Modes) (i : ℕ) : step δ v i = (p (deg i) δ : ℂ) * v i :=
  step_apply δ hδ hd v i

end Range

/-- The commutator [cos Θ, T_δ]. -/
def Kc (δ : ℝ) : Op := S * dgd (dp δ) - dgd (dp δ) * Sd

/-- The double commutator [cos Θ, [cos Θ, T_δ]]. -/
def JK (δ : ℝ) : Op := Jop * Kc δ - Kc δ * Jop

/-- The diagonal part of the double commutator. -/
def Gd (δ : ℝ) (i : ℕ) : ℝ := 2 * aSq i * dp δ (deg i) - 2 * cSq i * dp δ (deg i - 1)

/-- The diagonal part of the double commutator after subtracting the potential. -/
def Fd (δ : ℝ) (i : ℕ) : ℝ := Gd δ i - δ ^ 2 / 2 * (1 - aSq i - cSq i)

/-- The double commutator minus (δ²/2)(1 − cos² Θ). -/
def EJ (δ : ℝ) : Op := JK δ - ((δ ^ 2 / 2 : ℝ) : ℂ) • (1 - Jop * Jop)

section Range
variable (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
include hδ hd

theorem J_comm_step : Jop * step δ - step δ * Jop = Kc δ := by
  have hp := p_bddR hδ hd
  rw [step_eq_dgd hδ hd, Jop, Kc]
  have h1 : dgd (fun l => p l δ) * S = S * dgd fun l => p (l + 1) δ := dgd_mul_S hp
  have h2 : Sd * dgd (fun l => p l δ) = dgd (fun l => p (l + 1) δ) * Sd := Sd_mul_dgd hp
  have h3 : dgd (dp δ) = dgd (fun l => p l δ) - dgd fun l => p (l + 1) δ := by
    rw [dgd_sub hp hp.shift]
    rfl
  rw [h3, add_mul, mul_add, h1, h2, mul_sub, sub_mul]
  abel

theorem Kc_comm_step : Kc δ * step δ - step δ * Kc δ =
    S * dgd (fun l => dp δ l ^ 2) + dgd (fun l => dp δ l ^ 2) * Sd := by
  have hp := p_bddR hδ hd
  have hdd := dp_bddR hδ hd
  rw [step_eq_dgd hδ hd, Kc]
  have h1 : dgd (fun l => p l δ) * S = S * dgd fun l => p (l + 1) δ := dgd_mul_S hp
  have h2 : Sd * dgd (fun l => p l δ) = dgd (fun l => p (l + 1) δ) * Sd := Sd_mul_dgd hp
  have hc : dgd (dp δ) * dgd (fun l => p l δ) = dgd (fun l => p l δ) * dgd (dp δ) :=
    dgd_comm hdd hp
  have hc' : dgd (dp δ) * dgd (fun l => p (l + 1) δ) =
      dgd (fun l => p (l + 1) δ) * dgd (dp δ) := dgd_comm hdd hp.shift
  have h3 : dgd (dp δ) * (dgd (fun l => p l δ) - dgd fun l => p (l + 1) δ) =
      dgd fun l => dp δ l ^ 2 := by
    rw [dgd_sub hp hp.shift, dgd_mul hdd (hp.sub hp.shift)]
    exact dgd_congr fun l => by unfold dp; ring
  generalize dgd (fun l => p l δ) = T at *
  generalize dgd (fun l => p (l + 1) δ) = T' at *
  generalize dgd (dp δ) = D at *
  have a1 : (S * D) * T = S * (D * T) := mul_assoc _ _ _
  have a2 : (D * Sd) * T = (D * T') * Sd := by rw [mul_assoc, h2, ← mul_assoc]
  have a3 : T * (S * D) = S * (D * T') := by rw [← mul_assoc, h1, mul_assoc, ← hc']
  have a4 : T * (D * Sd) = (D * T) * Sd := by rw [← mul_assoc, ← hc]
  rw [← h3, sub_mul, mul_sub, a1, a2, a3, a4, mul_sub, mul_sub, sub_mul]
  abel

theorem Gd_bdd : Bdd fun i => (Gd δ i : ℂ) := by
  refine ⟨8 * δ, fun i => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_le.mp (dp_abs_le hδ hd (deg i))
  have h2 := abs_le.mp (dp_abs_le hδ hd (deg i - 1))
  have ha := aSq_nonneg i
  have ha' := aSq_le_one i
  have hc := cSq_nonneg i
  have hc' := cSq_le_one i
  unfold Gd
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h1.1 ha,
    mul_le_mul_of_nonneg_left h2.2 hc, mul_le_mul_of_nonneg_left h2.1 hc]

theorem J_comm_Kc :
    JK δ = S * S * dgd (ep δ) + dgd (ep δ) * Sd * Sd + dg fun i => (Gd δ i : ℂ) := by
  have hdd := dp_bddR hδ hd
  have r1 : dgd (dp δ) * S = S * dgd fun l => dp δ (l + 1) := dgd_mul_S hdd
  have r2 : Sd * dgd (dp δ) = dgd (fun l => dp δ (l + 1)) * Sd := Sd_mul_dgd hdd
  have r4 := S_dgd_Sd hdd
  have hE : dgd (ep δ) = dgd (dp δ) - dgd fun l => dp δ (l + 1) := by
    rw [dgd_sub hdd hdd.shift]
    rfl
  have hG : dg (fun i => (Gd δ i : ℂ)) =
      dg (fun i => (aSq i : ℂ)) * dgd (dp δ) + dgd (dp δ) * dg (fun i => (aSq i : ℂ)) -
        dg (fun j => ((cSq j * dp δ (deg j - 1) : ℝ) : ℂ)) -
        dg (fun j => ((cSq j * dp δ (deg j - 1) : ℝ) : ℂ)) :=
    op_ext fun v i => by
      simp only [sub_coord, add_coord, mul_coord, dg_apply (Gd_bdd hδ hd), dg_apply aSq_bdd,
        dg_apply (cSq_shift_bdd hdd), dgd_apply hdd]
      unfold Gd
      push_cast
      ring
  rw [hE, hG, JK, Kc, Jop]
  generalize dgd (dp δ) = D at *
  generalize dgd (fun l => dp δ (l + 1)) = D' at *
  generalize dg (fun j => ((cSq j * dp δ (deg j - 1) : ℝ) : ℂ)) = C2 at *
  have t0 : S * (S * D) = S * S * D := (mul_assoc _ _ _).symm
  have t1 : S * (D * Sd) = C2 := by rw [← mul_assoc, r4]
  have t2 : Sd * (S * D) = dg (fun i => (aSq i : ℂ)) * D := by rw [← mul_assoc, Sd_mul_S]
  have t3 : Sd * (D * Sd) = D' * Sd * Sd := by rw [← mul_assoc, r2]
  have t4 : (S * D) * S = S * S * D' := by rw [mul_assoc, r1, ← mul_assoc]
  have t5 : (S * D) * Sd = C2 := r4
  have t6 : (D * Sd) * S = D * dg (fun i => (aSq i : ℂ)) := by rw [mul_assoc, Sd_mul_S]
  rw [add_mul, mul_sub, mul_sub, mul_add, sub_mul, sub_mul, t0, t1, t2, t3, t4, t5, t6,
    mul_sub, sub_mul, sub_mul]
  abel

theorem Fd_bdd : Bdd fun i => (Fd δ i : ℂ) := by
  obtain ⟨C, hC⟩ := Gd_bdd hδ hd
  refine ⟨C + δ ^ 2 / 2 * 3, fun i => ?_⟩
  have h := hC i
  rw [Complex.norm_real, Real.norm_eq_abs] at h ⊢
  have ha := aSq_nonneg i
  have ha' := aSq_le_one i
  have hc := cSq_nonneg i
  have hc' := cSq_le_one i
  have h2 : |δ ^ 2 / 2 * (1 - aSq i - cSq i)| ≤ δ ^ 2 / 2 * 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ δ ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  unfold Fd
  exact (abs_sub _ _).trans (add_le_add h h2)

theorem EJ_eq :
    EJ δ = S * S * dgd (fun l => ep δ l + δ ^ 2 / 2) +
      dgd (fun l => ep δ l + δ ^ 2 / 2) * Sd * Sd + dg fun i => (Fd δ i : ℂ) := by
  have he := ep_bddR hδ hd
  have h1 : dgd (fun l => ep δ l + δ ^ 2 / 2) = dgd (ep δ) + ((δ ^ 2 / 2 : ℝ) : ℂ) • (1 : Op) := by
    rw [← dgd_const, dgd_add he (BddR.const _)]
  have h2 : dg (fun i => (Fd δ i : ℂ)) = dg (fun i => (Gd δ i : ℂ)) -
      ((δ ^ 2 / 2 : ℝ) : ℂ) • ((1 : Op) - dg (fun i => (aSq i : ℂ)) - dg fun i => (cSq i : ℂ)) :=
    op_ext fun v i => by
      simp only [sub_coord, smul_coord, one_coord, dg_apply (Fd_bdd hδ hd),
        dg_apply (Gd_bdd hδ hd), dg_apply aSq_bdd, dg_apply cSq_bdd]
      unfold Fd
      push_cast
      ring
  rw [EJ, J_comm_Kc hδ hd, Jop_sq, h1, h2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub,
    smul_add]
  abel

/-! ### Bounds -/

theorem dp_le_wt (l : ℕ) : |dp δ l| ≤ 2 * δ ^ 2 * wt l ^ 1 := by
  have h1 := dp_abs_lin hδ hd l
  have h2 := deg_add_two_le l
  rw [pow_one]
  nlinarith [sq_nonneg δ]

theorem dp_sq_le_wt (l : ℕ) : |dp δ l ^ 2| ≤ 8 * δ ^ 4 * wt l ^ 2 := by
  have h1 := dp_abs_lin hδ hd l
  have h2 := deg_add_two_sq_le l
  have h3 := wt_ge_one l
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [abs_pow]
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h5 : (((l : ℝ) + 2) * δ ^ 2) ^ 2 = ((l : ℝ) + 2) ^ 2 * δ ^ 4 := by ring
  have h6 : wt l ≤ wt l ^ 2 := by nlinarith
  have h7 : (0 : ℝ) ≤ δ ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h7, mul_le_mul_of_nonneg_left h6
    (by positivity : (0 : ℝ) ≤ 8 * δ ^ 4)]

theorem norm_Kc : ‖Kc δ‖ ≤ 4 * δ := by
  have h := dgd_norm_le (by positivity : (0 : ℝ) ≤ 2 * δ) (dp_abs_le hδ hd)
  have h1 : ‖S * dgd (dp δ)‖ ≤ 2 * δ :=
    (norm_mul_le _ _).trans (by nlinarith [S_norm, norm_nonneg S, norm_nonneg (dgd (dp δ))])
  have h2 : ‖dgd (dp δ) * Sd‖ ≤ 2 * δ :=
    (norm_mul_le _ _).trans (by nlinarith [Sd_norm, norm_nonneg Sd, norm_nonneg (dgd (dp δ))])
  exact (norm_sub_le _ _).trans (by linarith)

theorem maps_Kc_10 : Maps 1 0 (Kc δ) (4 * δ ^ 2) := by
  have hg : Maps (0 + 1) 0 (dgd (dp δ)) (2 * δ ^ 2) :=
    maps_dgd_gain (by positivity) 1 (dp_bddR hδ hd) (dp_le_wt hδ hd) 0
  have h1 := (maps_S 0).mul hg
  have h2 := hg.mul (maps_Sd 1)
  exact (h1.sub h2).mono (by norm_num; linarith [sq_nonneg δ])

theorem maps_Kc_21 : Maps 2 1 (Kc δ) (6 * δ ^ 2) := by
  have hg : Maps (1 + 1) 1 (dgd (dp δ)) (2 * δ ^ 2) :=
    maps_dgd_gain (by positivity) 1 (dp_bddR hδ hd) (dp_le_wt hδ hd) 1
  have h1 := (maps_S 1).mul hg
  have h2 := hg.mul (maps_Sd 2)
  exact (h1.sub h2).mono (by norm_num; linarith [sq_nonneg δ])

theorem norm_KT : ‖Kc δ * step δ - step δ * Kc δ‖ ≤ 8 * δ ^ 2 := by
  rw [Kc_comm_step hδ hd]
  have h : ‖dgd fun l => dp δ l ^ 2‖ ≤ 4 * δ ^ 2 :=
    dgd_norm_le (by positivity) fun l => by
      rw [abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg _) (dp_abs_le hδ hd l) 2
      nlinarith
  have h1 : ‖S * dgd fun l => dp δ l ^ 2‖ ≤ 4 * δ ^ 2 :=
    (norm_mul_le _ _).trans (by nlinarith [S_norm, norm_nonneg S, norm_nonneg (dgd fun l => dp δ l ^ 2)])
  have h2 : ‖dgd (fun l => dp δ l ^ 2) * Sd‖ ≤ 4 * δ ^ 2 :=
    (norm_mul_le _ _).trans (by nlinarith [Sd_norm, norm_nonneg Sd, norm_nonneg (dgd fun l => dp δ l ^ 2)])
  exact (norm_add_le _ _).trans (by linarith)

theorem maps_KT : Maps 2 0 (Kc δ * step δ - step δ * Kc δ) (16 * δ ^ 4) := by
  rw [Kc_comm_step hδ hd]
  have hg : Maps (0 + 2) 0 (dgd fun l => dp δ l ^ 2) (8 * δ ^ 4) :=
    maps_dgd_gain (by positivity) 2 (dp_sq_bddR hδ hd) (dp_sq_le_wt hδ hd) 0
  have h1 := (maps_S 0).mul hg
  have h2 := hg.mul (maps_Sd 2)
  exact (h1.add h2).mono (by norm_num; linarith [show (0 : ℝ) ≤ δ ^ 4 by positivity])

theorem Gd_abs_le (i : ℕ) : |Gd δ i| ≤ 10 * δ ^ 2 := by
  have ha := aSq_nonneg i
  have ha' := aSq_le_one i
  have hc := cSq_nonneg i
  have hc' := cSq_le_one i
  have hτ : (0 : ℝ) ≤ δ ^ 2 := sq_nonneg _
  unfold Gd
  cases hl : deg i with
  | zero =>
    have h1 := abs_le.mp (dp_abs_lin hδ hd 0)
    have hc0 : cSq i = 0 := by
      apply cSq_eq_zero
      intro h
      have := h.1
      have := h.2
      rw [hl] at *
      omega
    rw [hc0, mul_zero, zero_mul, sub_zero, abs_le]
    simp only [Nat.cast_zero, zero_add] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr ha') hτ
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h1.1 ha]
  | succ m =>
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hid := aSq_cSq i
    rw [hl] at hid
    push_cast at hid
    have he := abs_le.mp (ep_abs_le hδ hd m)
    have hdm := abs_le.mp (dp_abs_lin hδ hd m)
    have e : dp δ (m + 1) = dp δ m - ep δ m := by unfold ep; ring
    simp only [Nat.add_sub_cancel]
    rw [e]
    -- (2m+3) G = -(2m+3) 2 a e + 2 (1 - 2a - 2c) d
    have key : (2 * (m : ℝ) + 3) * (2 * aSq i * (dp δ m - ep δ m) - 2 * cSq i * dp δ m) =
        -(2 * (m : ℝ) + 3) * (2 * aSq i * ep δ m) + 2 * (1 - 2 * aSq i - 2 * cSq i) * dp δ m := by
      linear_combination (2 * dp δ m) * hid
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 3 := by linarith
    have hb : |(2 * (m : ℝ) + 3) * (2 * aSq i * (dp δ m - ep δ m) - 2 * cSq i * dp δ m)| ≤
        (2 * (m : ℝ) + 3) * (10 * δ ^ 2) := by
      rw [key]
      have hq : |1 - 2 * aSq i - 2 * cSq i| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |-(2 * (m : ℝ) + 3) * (2 * aSq i * ep δ m)| ≤ (2 * (m : ℝ) + 3) * (4 * δ ^ 2) := by
        rw [abs_mul, abs_neg, abs_of_pos hpos, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * aSq i)]
        have := ep_abs_le hδ hd m
        apply mul_le_mul_of_nonneg_left _ hpos.le
        nlinarith [abs_nonneg (ep δ m)]
      have h2 : |2 * (1 - 2 * aSq i - 2 * cSq i) * dp δ m| ≤ 6 * (((m : ℝ) + 2) * δ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
        have := dp_abs_lin hδ hd m
        nlinarith [abs_nonneg (dp δ m), abs_nonneg (1 - 2 * aSq i - 2 * cSq i)]
      have h3 := abs_add_le (-(2 * (m : ℝ) + 3) * (2 * aSq i * ep δ m))
        (2 * (1 - 2 * aSq i - 2 * cSq i) * dp δ m)
      nlinarith
    rw [abs_mul, abs_of_pos hpos] at hb
    exact le_of_mul_le_mul_left hb hpos

theorem norm_JK : ‖JK δ‖ ≤ 14 * δ ^ 2 := by
  rw [J_comm_Kc hδ hd]
  have he : ‖dgd (ep δ)‖ ≤ 2 * δ ^ 2 := dgd_norm_le (by positivity) (ep_abs_le hδ hd)
  have hG : ‖dg fun i => (Gd δ i : ℂ)‖ ≤ 10 * δ ^ 2 :=
    dg_norm_le (by positivity) fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Gd_abs_le hδ hd i
  have hS := S_norm
  have hSd := Sd_norm
  have h1 : ‖S * S * dgd (ep δ)‖ ≤ 2 * δ ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    have : ‖S * S‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg S])
    nlinarith [norm_nonneg (S * S), norm_nonneg (dgd (ep δ))]
  have h2 : ‖dgd (ep δ) * Sd * Sd‖ ≤ 2 * δ ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    have : ‖dgd (ep δ) * Sd‖ ≤ 2 * δ ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Sd, norm_nonneg (dgd (ep δ))])
    nlinarith [norm_nonneg Sd, norm_nonneg (dgd (ep δ) * Sd)]
  have h3 := norm_add_le (S * S * dgd (ep δ)) (dgd (ep δ) * Sd * Sd)
  exact (norm_add_le _ _).trans (by linarith)

theorem maps_JK : Maps 2 2 (JK δ) (44 * δ ^ 2) := by
  rw [J_comm_Kc hδ hd]
  have he : Maps 2 2 (dgd (ep δ)) (2 * δ ^ 2) := maps_dgd (by positivity) (ep_abs_le hδ hd) 2
  have hG : Maps 2 2 (dg fun i => (Gd δ i : ℂ)) (10 * δ ^ 2) :=
    maps_dg (by positivity) (fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Gd_abs_le hδ hd i) 2
  have h1 := ((maps_S 2).mul (maps_S 2)).mul he
  have h2 := (he.mul (maps_Sd 2)).mul (maps_Sd 2)
  exact ((h1.add h2).add hG).mono (by norm_num; linarith [sq_nonneg δ])

theorem ep_shift_bddR : BddR fun l => ep δ l + δ ^ 2 / 2 :=
  (ep_bddR hδ hd).add (BddR.const _)

theorem ep_shift_le_wt (l : ℕ) : |ep δ l + δ ^ 2 / 2| ≤ 288 * δ ^ 4 * wt l ^ 2 := by
  have h1 := ep_expand hδ hd l
  have h2 := deg_add_three_sq_le l
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h3 : ((l : ℝ) + 3) ^ 4 ≤ 144 * wt l ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  have h4 : (0 : ℝ) ≤ δ ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]

theorem Fd_le_wt (i : ℕ) : ‖(Fd δ i : ℂ)‖ ≤ 256 * δ ^ 4 * wt (deg i) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have ha := aSq_nonneg i
  have ha' := aSq_le_one i
  have hc := cSq_nonneg i
  have hc' := cSq_le_one i
  have h4 : (0 : ℝ) ≤ δ ^ 4 := by positivity
  have hid := aSq_cSq i
  have hw := deg_add_two_sq_le (deg i)
  have hw2 : ((deg i : ℝ) + 2) ^ 4 ≤ 64 * wt (deg i) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hw 2
    nlinarith
  have hη := abs_le.mp (dp_expand hδ hd (deg i))
  unfold Fd Gd
  cases hl : deg i with
  | zero =>
    have hc0 : cSq i = 0 := by
      apply cSq_eq_zero
      intro h
      have := h.1
      have := h.2
      rw [hl] at *
      omega
    rw [hl] at hid hη hw2
    rw [hc0] at hid ⊢
    norm_num at hid hη hw2 ⊢
    have e : 2 * aSq i * dp δ 0 - δ ^ 2 / 2 * (1 - aSq i) =
        2 * aSq i * (dp δ 0 - δ ^ 2 / 2) := by
      linear_combination (δ ^ 2 / 2) * hid
    rw [e, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hη.2 ha,
      mul_le_mul_of_nonneg_left hη.1 ha]
  | succ m =>
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [hl] at hid hη hw2
    push_cast at hid hη hw2
    have hη' := abs_le.mp (dp_expand hδ hd m)
    simp only [Nat.add_sub_cancel]
    have e : 2 * aSq i * dp δ (m + 1) - 2 * cSq i * dp δ m - δ ^ 2 / 2 * (1 - aSq i - cSq i) =
        2 * aSq i * (dp δ (m + 1) - ((m : ℝ) + 1 + 1) * δ ^ 2 / 2) -
          2 * cSq i * (dp δ m - ((m : ℝ) + 1) * δ ^ 2 / 2) := by
      linear_combination (δ ^ 2 / 2) * hid
    have hm : ((m : ℝ) + 2) ^ 4 * δ ^ 4 ≤ ((m : ℝ) + 1 + 2) ^ 4 * δ ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 4) h4
    rw [e, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hη.2 ha,
      mul_le_mul_of_nonneg_left hη.1 ha, mul_le_mul_of_nonneg_left hη'.2 hc,
      mul_le_mul_of_nonneg_left hη'.1 hc, mul_le_mul_of_nonneg_right hw2 h4]

theorem maps_EJ : Maps 2 0 (EJ δ) (832 * δ ^ 4) := by
  rw [EJ_eq hδ hd]
  have he : Maps (0 + 2) 0 (dgd fun l => ep δ l + δ ^ 2 / 2) (288 * δ ^ 4) :=
    maps_dgd_gain (by positivity) 2 (ep_shift_bddR hδ hd) (ep_shift_le_wt hδ hd) 0
  have hF : Maps (0 + 2) 0 (dg fun i => (Fd δ i : ℂ)) (256 * δ ^ 4) :=
    maps_dg_gain (by positivity) 2 (Fd_bdd hδ hd) (Fd_le_wt hδ hd) 0
  have h1 := ((maps_S 0).mul (maps_S 0)).mul he
  have h2 := (he.mul (maps_Sd 2)).mul (maps_Sd 2)
  exact ((h1.add h2).add hF).mono (by norm_num; linarith [show (0 : ℝ) ≤ δ ^ 4 by positivity])

theorem maps_step (k : ℕ) : Maps k k (step δ) 1 := by
  rw [step_eq_dgd hδ hd]
  exact maps_dgd zero_le_one (fun l => p_abs_le_one l δ hδ hd) k

theorem maps_step_sub_one : Maps 2 0 (step δ - 1) (2 * δ ^ 2) := by
  have hp := p_bddR hδ hd
  have e : step δ - 1 = dgd fun l => p l δ - 1 := by
    rw [step_eq_dgd hδ hd, ← dgd_one, dgd_sub hp (BddR.const 1)]
  rw [e]
  have h : Maps (0 + 2) 0 (dgd fun l => p l δ - 1) (2 * δ ^ 2) :=
    maps_dgd_gain (by positivity) 2 (hp.sub (BddR.const 1)) (fun l => by
      have h1 := one_sub_p_le hδ hd l
      rw [abs_sub_comm] at h1
      have h2 := lam_le_wt l
      have h3 := wt_ge_one l
      have h4 : wt l ≤ wt l ^ 2 := by nlinarith
      nlinarith [sq_nonneg δ, lam_nonneg l, mul_le_mul_of_nonneg_left (h2.trans h4)
        (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)]) 0
  exact h

end Range

end Pendulum.Sphere
