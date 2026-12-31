module

public import Spherical.Step
public import Mathlib.Analysis.Complex.Basic

/-!
# Diagonal multipliers on the harmonic modes

The index i carries the degree ⌊√i⌋, as in `Spherical.Modes`. Here we
collect multiplication by an arbitrary bounded sequence, its algebra, and
the special case of a multiplier depending on the degree alone.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical
open Finset ContinuousLinearMap Filter Topology
open scoped lp InnerProductSpace

/-- Degree of the mode with index i. -/
def deg (i : ℕ) : ℕ := i.sqrt

theorem op_ext {A B : Op} (h : ∀ (v : Modes) (i : ℕ), A v i = B v i) : A = B :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun i => h v i)

theorem add_coord (A B : Op) (v : Modes) (i : ℕ) : (A + B) v i = A v i + B v i := rfl
theorem sub_coord (A B : Op) (v : Modes) (i : ℕ) : (A - B) v i = A v i - B v i := rfl
theorem neg_coord (A : Op) (v : Modes) (i : ℕ) : (-A) v i = -(A v i) := rfl
theorem smul_coord (c : ℂ) (A : Op) (v : Modes) (i : ℕ) : (c • A) v i = c * A v i := rfl
theorem mul_coord (A B : Op) (v : Modes) : (A * B) v = A (B v) := rfl
theorem one_coord (v : Modes) : (1 : Op) v = v := rfl

theorem norm_le_of_apply {A : Op} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) : ‖A‖ ≤ C :=
  opNorm_le_bound _ hC h

theorem apply_le (A : Op) (v : Modes) : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v

theorem one_norm_le : ‖(1 : Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem norm_mul_le_one {A B : Op} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le _ _).trans
    ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))


theorem basis_apply (j i : ℕ) : basis j i = if i = j then 1 else 0 := by
  rw [basis, lp.single_apply, Pi.single_apply]

theorem coord_eq_inner (v : Modes) (j : ℕ) : v j = ⟪basis j, v⟫_ℂ := by
  rw [basis, lp.inner_single_left]
  simp

/-- A sequence of multipliers is bounded. -/
def Bdd (f : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C

theorem Bdd.const (c : ℂ) : Bdd fun _ => c := ⟨‖c‖, fun _ => le_rfl⟩

theorem Bdd.mul {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun i => f i * g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun i => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC i) (hD i) (norm_nonneg _) ((norm_nonneg _).trans (hC i))

theorem Bdd.add {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun i => f i + g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun i => (norm_add_le _ _).trans (add_le_add (hC i) (hD i))⟩

theorem Bdd.sub {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun i => f i - g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun i => (norm_sub_le _ _).trans (add_le_add (hC i) (hD i))⟩

theorem dg_memℓp {f : ℕ → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) (v : Modes) :
    Memℓp (fun i => f i * v i) 2 :=
  ((lp.memℓp v).norm.const_mul C).mono fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _)

open Classical in
/-- Multiplication by a bounded sequence. It is zero for an unbounded one. -/
def dg (f : ℕ → ℂ) : Op :=
  if h : Bdd f then
    let A : Modes →ₗ[ℂ] Modes :=
      { toFun := fun v => ⟨fun i => f i * v i, dg_memℓp h.choose_spec v⟩
        map_add' := fun v w => lp.ext (funext fun i => mul_add _ _ _)
        map_smul' := fun c v => lp.ext (funext fun i => mul_left_comm _ c _) }
    A.mkContinuous |h.choose| fun v => by
      have hC : ‖((|h.choose| : ℝ) : ℂ) • v‖ = |h.choose| * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      rw [← hC]
      refine lp.norm_mono (by norm_num) fun i => ?_
      change ‖f i * v i‖ ≤ ‖((|h.choose| : ℝ) : ℂ) * v i‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_right ((h.choose_spec i).trans (le_abs_self _)) (norm_nonneg _)
  else 0

theorem dg_apply {f : ℕ → ℂ} (hf : Bdd f) (v : Modes) (i : ℕ) : dg f v i = f i * v i := by
  rw [dg, dite_eq_left hf]
  rfl

theorem dg_norm_le {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) : ‖dg f‖ ≤ C := by
  apply norm_le_of_apply hC
  intro v
  have h : ‖((C : ℝ) : ℂ) • v‖ = C * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  rw [← h]
  refine lp.norm_mono (by norm_num) fun i => ?_
  change ‖dg f v i‖ ≤ ‖((C : ℝ) : ℂ) * v i‖
  rw [dg_apply ⟨C, hf⟩, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _)

theorem dg_mul {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) :
    dg f * dg g = dg fun i => f i * g i :=
  op_ext fun v i => by
    rw [mul_coord, dg_apply hf, dg_apply hg, dg_apply (hf.mul hg), mul_assoc]

theorem dg_add {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) :
    dg f + dg g = dg fun i => f i + g i :=
  op_ext fun v i => by
    rw [add_coord, dg_apply hf, dg_apply hg, dg_apply (hf.add hg), add_mul]

theorem dg_sub {f g : ℕ → ℂ} (hf : Bdd f) (hg : Bdd g) :
    dg f - dg g = dg fun i => f i - g i :=
  op_ext fun v i => by
    rw [sub_coord, dg_apply hf, dg_apply hg, dg_apply (hf.sub hg), sub_mul]

theorem dg_smul (c : ℂ) {f : ℕ → ℂ} (hf : Bdd f) : c • dg f = dg fun i => c * f i :=
  op_ext fun v i => by
    rw [smul_coord, dg_apply hf, dg_apply ((Bdd.const c).mul hf), mul_assoc]

theorem dg_one : dg (fun _ => (1 : ℂ)) = 1 :=
  op_ext fun v i => by rw [dg_apply (Bdd.const 1), one_mul, one_coord]

theorem dg_congr {f g : ℕ → ℂ} (h : ∀ i, f i = g i) : dg f = dg g := by
  rw [show f = g from funext h]

/-! ### Multipliers of the degree -/

/-- A real sequence indexed by the degree is bounded. -/
def BddR (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ l, |f l| ≤ C

theorem BddR.bdd {f : ℕ → ℝ} (hf : BddR f) : Bdd fun i => (f (deg i) : ℂ) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC _⟩

theorem BddR.const (c : ℝ) : BddR fun _ => c := ⟨|c|, fun _ => le_rfl⟩

theorem BddR.of_le {f : ℕ → ℝ} {C : ℝ} (h : ∀ l, |f l| ≤ C) : BddR f := ⟨C, h⟩

theorem BddR.mul {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) : BddR fun l => f l * g l := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun l => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC l) (hD l) (abs_nonneg _) ((abs_nonneg _).trans (hC l))

theorem BddR.add {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) : BddR fun l => f l + g l := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun l => (abs_add_le _ _).trans (add_le_add (hC l) (hD l))⟩

theorem BddR.sub {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) : BddR fun l => f l - g l := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun l => (abs_sub _ _).trans (add_le_add (hC l) (hD l))⟩

theorem BddR.shift {f : ℕ → ℝ} (hf : BddR f) : BddR fun l => f (l + 1) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun l => hC _⟩

/-- Multiplication by a real function of the degree. -/
def dgd (f : ℕ → ℝ) : Op := dg fun i => (f (deg i) : ℂ)

theorem dgd_apply {f : ℕ → ℝ} (hf : BddR f) (v : Modes) (i : ℕ) :
    dgd f v i = (f (deg i) : ℂ) * v i := dg_apply hf.bdd v i

theorem dgd_norm_le {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ l, |f l| ≤ C) : ‖dgd f‖ ≤ C :=
  dg_norm_le hC fun i => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf _

theorem dgd_mul {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) :
    dgd f * dgd g = dgd fun l => f l * g l := by
  rw [dgd, dgd, dg_mul hf.bdd hg.bdd, dgd]
  exact dg_congr fun i => by push_cast; rfl

theorem dgd_add {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) :
    dgd f + dgd g = dgd fun l => f l + g l := by
  rw [dgd, dgd, dg_add hf.bdd hg.bdd, dgd]
  exact dg_congr fun i => by push_cast; rfl

theorem dgd_sub {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) :
    dgd f - dgd g = dgd fun l => f l - g l := by
  rw [dgd, dgd, dg_sub hf.bdd hg.bdd, dgd]
  exact dg_congr fun i => by push_cast; rfl

theorem dgd_smul (c : ℝ) {f : ℕ → ℝ} (hf : BddR f) : (c : ℂ) • dgd f = dgd fun l => c * f l := by
  rw [dgd, dg_smul _ hf.bdd, dgd]
  exact dg_congr fun i => by push_cast; rfl

theorem dgd_one : dgd (fun _ => (1 : ℝ)) = 1 := by
  rw [dgd, ← dg_one]
  exact dg_congr fun i => by push_cast; rfl

theorem dgd_congr {f g : ℕ → ℝ} (h : ∀ l, f l = g l) : dgd f = dgd g := by
  rw [show f = g from funext h]

theorem dgd_comm {f g : ℕ → ℝ} (hf : BddR f) (hg : BddR g) : dgd f * dgd g = dgd g * dgd f := by
  rw [dgd_mul hf hg, dgd_mul hg hf]
  exact dgd_congr fun l => mul_comm _ _

/-- A degree multiplier commutes with every bounded multiplier. -/
theorem dgd_dg_comm {f : ℕ → ℝ} {g : ℕ → ℂ} (hf : BddR f) (hg : Bdd g) :
    dgd f * dg g = dg g * dgd f := by
  rw [dgd, dg_mul hf.bdd hg, dg_mul hg hf.bdd]
  exact dg_congr fun i => mul_comm _ _

/-! ### Comparison with the operators of `Spherical` -/

theorem diag_eq_dgd (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) : diag f hf = dgd f :=
  op_ext fun v i => by rw [diag_apply, dgd_apply ⟨1, hf⟩]; rfl

theorem step_eq_dgd {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    step δ = dgd fun l => p l δ :=
  op_ext fun v i => by
    rw [step_apply δ hδ hd, dgd_apply ⟨1, fun l => p_abs_le_one l δ hδ hd⟩]
    rfl

theorem p_bddR {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) : BddR fun l => p l δ :=
  ⟨1, fun l => p_abs_le_one l δ hδ hd⟩

/-! ### Positivity of a nonnegative multiplier -/

theorem re_inner_dgd_nonneg {f : ℕ → ℝ} (hf : BddR f) (h0 : ∀ l, 0 ≤ f l) (v : Modes) :
    0 ≤ (⟪v, dgd f v⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner v (dgd f v))]
  refine tsum_nonneg fun i => ?_
  rw [dgd_apply hf, RCLike.inner_apply, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (h0 _) (Complex.normSq_nonneg _)

end Pendulum.Sphere
