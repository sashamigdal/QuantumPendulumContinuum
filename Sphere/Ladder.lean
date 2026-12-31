module

public import Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The matrix of cos Θ in harmonic coordinates

The index i = l² + k, 0 ≤ k ≤ 2l, labels the harmonic of degree l with
magnetic number m = k − l. Multiplication by cos Θ preserves m and couples
the degrees l and l ± 1, with the matrix element
((l+1)² − m²)^{1/2} ((2l+1)(2l+3))^{-1/2} between l and l+1. The raising
part S and its adjoint are defined directly on the coordinates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical
open Finset ContinuousLinearMap Filter Topology
open scoped lp InnerProductSpace ENNReal

/-! ### The index maps -/

/-- Index of the mode with the same magnetic number in the next degree. -/
def up (i : ℕ) : ℕ := i + 2 * deg i + 2

/-- Index of the mode with the same magnetic number in the previous degree, if any. -/
def down (i : ℕ) : ℕ := i - 2 * deg i

theorem deg_bounds (i : ℕ) : deg i * deg i ≤ i ∧ i ≤ deg i * deg i + 2 * deg i := by
  have h1 := Nat.sqrt_le i
  have h2 := Nat.lt_succ_sqrt i
  have e : (i.sqrt).succ * (i.sqrt).succ = i.sqrt * i.sqrt + 2 * i.sqrt + 1 := by
    simp only [Nat.succ_eq_add_one]
    ring
  rw [e] at h2
  exact ⟨h1, Nat.lt_succ_iff.mp h2⟩

theorem deg_up (i : ℕ) : deg (up i) = deg i + 1 := by
  obtain ⟨h1, h2⟩ := deg_bounds i
  change (up i).sqrt = deg i + 1
  symm
  rw [Nat.eq_sqrt]
  unfold up
  constructor <;> nlinarith

theorem down_up (i : ℕ) : down (up i) = i := by
  rw [down, deg_up, up]
  omega

theorem up_injective : Function.Injective up :=
  Function.LeftInverse.injective down_up

/-- The mode has a neighbour of the same magnetic number in the previous degree. -/
def Inner (j : ℕ) : Prop := deg j * deg j < j ∧ j < deg j * deg j + 2 * deg j

theorem inner_up (i : ℕ) : Inner (up i) := by
  obtain ⟨h1, h2⟩ := deg_bounds i
  rw [Inner, deg_up]
  unfold up
  constructor <;> nlinarith

theorem deg_down {j : ℕ} (h : Inner j) : deg (down j) + 1 = deg j := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, deg j = m + 1 := by
    cases hs : deg j with
    | zero => rw [hs] at h1 h2; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at h1 h2 ⊢
  have hA : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  have hd : deg (down j) = m := by
    change (down j).sqrt = m
    symm
    rw [Nat.eq_sqrt, down, hm]
    constructor <;> omega
  rw [hd]

theorem up_down {j : ℕ} (h : Inner j) : up (down j) = j := by
  have hd := deg_down h
  obtain ⟨h1, h2⟩ := h
  have h3 : 2 * deg j ≤ j := by nlinarith
  rw [up]
  have : deg (down j) = deg j - 1 := by omega
  rw [this, down]
  omega

theorem not_inner (j : ℕ) (h : ¬ Inner j) :
    j = deg j * deg j ∨ j = deg j * deg j + 2 * deg j := by
  obtain ⟨h1, h2⟩ := deg_bounds j
  unfold Inner at h
  omega

theorem up_down_ne {j : ℕ} (h : ¬ Inner j) : up (down j) ≠ j := fun e => h (e ▸ inner_up _)

theorem deg_sq_le (i : ℕ) : (deg i : ℝ) ^ 2 ≤ i := by
  have := (deg_bounds i).1
  rw [sq]
  exact_mod_cast this

theorem le_deg_sq (i : ℕ) : (i : ℝ) ≤ (deg i : ℝ) ^ 2 + 2 * deg i := by
  have := (deg_bounds i).2
  rw [sq]
  exact_mod_cast this

theorem cast_up (i : ℕ) : ((up i : ℕ) : ℝ) = i + 2 * deg i + 2 := by
  unfold up
  push_cast
  ring

/-! ### The matrix elements -/

/-- Squared matrix element of cos Θ between the modes i and `up i`. -/
def aSq (i : ℕ) : ℝ :=
  ((i : ℝ) - (deg i : ℝ) ^ 2 + 1) * (((deg i : ℝ) + 1) ^ 2 - i) /
    ((2 * (deg i : ℝ) + 1) * (2 * (deg i : ℝ) + 3))

/-- Squared matrix element of cos Θ between the modes j and `down j`.
It vanishes at both ends of a degree. -/
def cSq (j : ℕ) : ℝ :=
  ((j : ℝ) - (deg j : ℝ) ^ 2) * ((deg j : ℝ) ^ 2 + 2 * (deg j : ℝ) - j) /
    ((2 * (deg j : ℝ) - 1) * (2 * (deg j : ℝ) + 1))

theorem aSq_nonneg (i : ℕ) : 0 ≤ aSq i := by
  have h1 := deg_sq_le i
  have h2 := le_deg_sq i
  have hl : (0 : ℝ) ≤ deg i := Nat.cast_nonneg _
  unfold aSq
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by linarith) (by nlinarith)

theorem aSq_le_one (i : ℕ) : aSq i ≤ 1 := by
  have h1 := deg_sq_le i
  have h2 := le_deg_sq i
  have hl : (0 : ℝ) ≤ deg i := Nat.cast_nonneg _
  unfold aSq
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem two_deg_sub_one_ne (j : ℕ) : (2 * (deg j : ℝ) - 1) ≠ 0 := by
  intro h
  have h' : ((2 * deg j : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective h'
  omega

theorem cSq_nonneg (j : ℕ) : 0 ≤ cSq j := by
  have h1 := deg_sq_le j
  have h2 := le_deg_sq j
  unfold cSq
  rcases Nat.eq_zero_or_pos (deg j) with h | h
  · have hj : (j : ℝ) = 0 := by
      have e : ((deg j : ℕ) : ℝ) = 0 := by rw [h]; exact Nat.cast_zero
      rw [e] at h2
      have h3 : (j : ℝ) ≤ 0 := h2.trans (le_of_eq (by norm_num))
      exact le_antisymm h3 (Nat.cast_nonneg _)
    rw [h, hj]
    norm_num
  · have hl : (1 : ℝ) ≤ deg j := by exact_mod_cast h
    apply div_nonneg _ (by nlinarith)
    exact mul_nonneg (by linarith) (by linarith)

theorem cSq_le_one (j : ℕ) : cSq j ≤ 1 := by
  have h1 := deg_sq_le j
  have h2 := le_deg_sq j
  rcases Nat.eq_zero_or_pos (deg j) with h | h
  · have hj : (j : ℝ) = 0 := by
      have e : ((deg j : ℕ) : ℝ) = 0 := by rw [h]; exact Nat.cast_zero
      rw [e] at h2
      have h3 : (j : ℝ) ≤ 0 := h2.trans (le_of_eq (by norm_num))
      exact le_antisymm h3 (Nat.cast_nonneg _)
    unfold cSq
    rw [h, hj]
    norm_num
  · have hl : (1 : ℝ) ≤ deg j := by exact_mod_cast h
    unfold cSq
    rw [div_le_one (by nlinarith)]
    nlinarith [sq_nonneg ((j : ℝ) - (deg j : ℝ) ^ 2 - deg j)]

theorem cSq_up (i : ℕ) : cSq (up i) = aSq i := by
  unfold cSq aSq
  rw [deg_up, cast_up]
  push_cast
  congr 1 <;> ring

/-- The relation between the two matrix elements of a mode. It encodes
[cos Θ, [cos Θ, Δ]] = −2 sin² Θ. -/
theorem aSq_cSq (i : ℕ) :
    aSq i * (2 * (deg i : ℝ) + 3) - cSq i * (2 * (deg i : ℝ) - 1) = 1 := by
  have hl : (0 : ℝ) ≤ deg i := Nat.cast_nonneg _
  have h1 : (2 * (deg i : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (deg i : ℝ) + 3) ≠ 0 := by positivity
  have hm := two_deg_sub_one_ne i
  have e1 : aSq i * (2 * (deg i : ℝ) + 3) =
      ((i : ℝ) - (deg i : ℝ) ^ 2 + 1) * (((deg i : ℝ) + 1) ^ 2 - i) / (2 * (deg i : ℝ) + 1) := by
    unfold aSq
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h3) h1]
    ring
  have e2 : cSq i * (2 * (deg i : ℝ) - 1) =
      ((i : ℝ) - (deg i : ℝ) ^ 2) * ((deg i : ℝ) ^ 2 + 2 * (deg i : ℝ) - i) /
        (2 * (deg i : ℝ) + 1) := by
    unfold cSq
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hm h1) h1]
    ring
  rw [e1, e2, ← sub_div, div_eq_one_iff_eq h1]
  ring

theorem cSq_eq_zero {j : ℕ} (h : ¬ Inner j) : cSq j = 0 := by
  unfold cSq
  rcases not_inner j h with e | e
  · have : (j : ℝ) = (deg j : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast e
    rw [this, sub_self, zero_mul, zero_div]
  · have : (j : ℝ) = (deg j : ℝ) ^ 2 + 2 * deg j := by
      rw [sq]
      exact_mod_cast e
    rw [this, sub_self, mul_zero, zero_div]

/-- Matrix element between the modes i and `up i`. -/
def a (i : ℕ) : ℝ := Real.sqrt (aSq i)

/-- Matrix element between the modes j and `down j`. -/
def c (j : ℕ) : ℝ := Real.sqrt (cSq j)

theorem a_nonneg (i : ℕ) : 0 ≤ a i := Real.sqrt_nonneg _
theorem c_nonneg (j : ℕ) : 0 ≤ c j := Real.sqrt_nonneg _

theorem a_le_one (i : ℕ) : a i ≤ 1 := by
  rw [a, Real.sqrt_le_one]
  exact aSq_le_one i

theorem a_mul_self (i : ℕ) : a i * a i = aSq i := Real.mul_self_sqrt (aSq_nonneg i)
theorem c_mul_self (j : ℕ) : c j * c j = cSq j := Real.mul_self_sqrt (cSq_nonneg j)

theorem c_up (i : ℕ) : c (up i) = a i := by rw [c, cSq_up, a]

theorem c_eq_zero {j : ℕ} (h : ¬ Inner j) : c j = 0 := by
  rw [c, cSq_eq_zero h, Real.sqrt_zero]

theorem a_down {j : ℕ} (h : Inner j) : a (down j) = c j := by
  rw [← c_up, up_down h]

/-! ### The lowering operator -/

theorem memℓp_comp_up (v : Modes) : Memℓp (fun i => v (up i)) 2 := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  exact (memℓp_gen_iff (by norm_num)).mpr (h.comp_injective up_injective)

theorem sd_memℓp (v : Modes) : Memℓp (fun i => (a i : ℂ) * v (up i)) 2 :=
  ((memℓp_comp_up v).norm.const_mul 1).mono fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a_nonneg i)]
    exact mul_le_mul_of_nonneg_right (a_le_one i) (norm_nonneg _)

/-- The lowering part of cos Θ as a linear map. -/
def sdLin : Modes →ₗ[ℂ] Modes where
  toFun v := ⟨fun i => (a i : ℂ) * v (up i), sd_memℓp v⟩
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' z _ := lp.ext (funext fun _ => mul_left_comm _ z _)

theorem sdLin_norm (v : Modes) : ‖sdLin v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  have h1 := parseval (sdLin v)
  have h2 := parseval v
  have hs : Summable fun i => ‖v (up i)‖ ^ 2 := h2.summable.comp_injective up_injective
  have hle : ‖sdLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← h1.tsum_eq, ← h2.tsum_eq]
    refine (h1.summable.tsum_le_tsum (fun i => ?_) hs).trans
      (tsum_comp_le_tsum_of_inj h2.summable (fun _ => sq_nonneg _) up_injective)
    change ‖(a i : ℂ) * v (up i)‖ ^ 2 ≤ ‖v (up i)‖ ^ 2
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a_nonneg i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a_le_one i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hle

/-- The lowering part of cos Θ: it takes the mode `up i` to a(i) times the mode i. -/
def Sd : Op := sdLin.mkContinuous 1 sdLin_norm

theorem Sd_apply (v : Modes) (i : ℕ) : Sd v i = (a i : ℂ) * v (up i) := rfl

theorem Sd_norm : ‖Sd‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The raising part of cos Θ, the adjoint of the lowering part. -/
def S : Op := adjoint Sd

theorem S_norm : ‖S‖ ≤ 1 := by
  rw [S, LinearIsometryEquiv.norm_map]
  exact Sd_norm

theorem adjoint_S : adjoint S = Sd := adjoint_adjoint Sd

theorem S_apply (v : Modes) (j : ℕ) : S v j = (c j : ℂ) * v (down j) := by
  rw [coord_eq_inner (S v) j, S, adjoint_inner_right, lp.inner_eq_tsum]
  rw [tsum_eq_single (down j)]
  · rw [Sd_apply, basis_apply]
    by_cases h : Inner j
    · rw [ite_eq_left (up_down h), a_down h, mul_one]
      simp [mul_comm]
    · rw [ite_eq_right (up_down_ne h), c_eq_zero h]
      simp
  · intro i hi
    rw [Sd_apply, basis_apply, ite_eq_right]
    · simp
    · intro e
      exact hi (by rw [← e, down_up])

/-! ### Relations -/

theorem aSq_bdd : Bdd fun i => (aSq i : ℂ) :=
  ⟨1, fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aSq_nonneg i)]
    exact aSq_le_one i⟩

theorem cSq_bdd : Bdd fun i => (cSq i : ℂ) :=
  ⟨1, fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cSq_nonneg i)]
    exact cSq_le_one i⟩

theorem Sd_mul_S : Sd * S = dg fun i => (aSq i : ℂ) :=
  op_ext fun v i => by
    rw [mul_coord, Sd_apply, S_apply, c_up, down_up, dg_apply aSq_bdd, ← mul_assoc,
      ← Complex.ofReal_mul, a_mul_self]

theorem S_mul_Sd : S * Sd = dg fun i => (cSq i : ℂ) :=
  op_ext fun v j => by
    rw [mul_coord, S_apply, Sd_apply, dg_apply cSq_bdd]
    by_cases h : Inner j
    · rw [up_down h, a_down h, ← mul_assoc, ← Complex.ofReal_mul, c_mul_self]
    · rw [c_eq_zero h, cSq_eq_zero h]
      simp

/-- A multiplier of the degree passes through the raising operator with a shift. -/
theorem dgd_mul_S {f : ℕ → ℝ} (hf : BddR f) : dgd f * S = S * dgd fun l => f (l + 1) :=
  op_ext fun v j => by
    rw [mul_coord, mul_coord, dgd_apply hf, S_apply, S_apply, dgd_apply hf.shift]
    by_cases h : Inner j
    · rw [deg_down h]
      ring
    · rw [c_eq_zero h]
      simp

theorem Sd_mul_dgd {f : ℕ → ℝ} (hf : BddR f) : Sd * dgd f = dgd (fun l => f (l + 1)) * Sd :=
  op_ext fun v i => by
    rw [mul_coord, mul_coord, Sd_apply, dgd_apply hf, dgd_apply hf.shift, Sd_apply, deg_up]
    ring

theorem cSq_shift_bdd {f : ℕ → ℝ} (hf : BddR f) :
    Bdd fun j => ((cSq j * f (deg j - 1) : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun j => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cSq_nonneg j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cSq_le_one j)).trans (hC _)

theorem S_dgd_Sd {f : ℕ → ℝ} (hf : BddR f) :
    S * dgd f * Sd = dg fun j => ((cSq j * f (deg j - 1) : ℝ) : ℂ) :=
  op_ext fun v j => by
    rw [mul_coord, mul_coord, S_apply, dgd_apply hf, Sd_apply, dg_apply (cSq_shift_bdd hf)]
    by_cases h : Inner j
    · have hd : deg (down j) = deg j - 1 := by have := deg_down h; omega
      rw [up_down h, a_down h, hd, ← c_mul_self]
      push_cast
      ring
    · rw [c_eq_zero h, cSq_eq_zero h]
      simp

/-! ### The operator of cos Θ -/

/-- Multiplication by cos Θ in harmonic coordinates. -/
def Jop : Op := S + Sd

theorem Jop_norm : ‖Jop‖ ≤ 2 :=
  (norm_add_le _ _).trans (by linarith [S_norm, Sd_norm])

theorem adjoint_Jop : adjoint Jop = Jop := by
  rw [Jop, map_add, adjoint_S, S, add_comm]

theorem inner_Jop_im (u : Modes) : (⟪u, Jop u⟫_ℂ).im = 0 := by
  have h1 := adjoint_inner_left Jop u u
  rw [adjoint_Jop] at h1
  have h2 := inner_conj_symm (𝕜 := ℂ) u (Jop u)
  rw [h1] at h2
  have h3 := congrArg Complex.im h2
  rw [Complex.conj_im] at h3
  linarith

theorem Jop_sq :
    Jop * Jop = S * S + Sd * Sd + dg (fun i => (cSq i : ℂ)) + dg fun i => (aSq i : ℂ) := by
  rw [← S_mul_Sd, ← Sd_mul_S, Jop]
  simp only [mul_add, add_mul]
  abel

end Pendulum.Sphere
