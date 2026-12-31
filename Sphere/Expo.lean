module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-parameter groups of bounded operators on a Hilbert space

For a bounded operator X we write `ex X s` for exp(sX) with real s.
The file gives the energy bound for a dissipative generator, the
comparison of two groups, the second-order expansion on a vector and
the expansion of a conjugated operator.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Filter Topology Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The group exp(sX) at real times. -/
def ex (X : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := NormedSpace.exp ((s : ℂ) • X)

omit [CompleteSpace E] in
theorem ex_zero (X : E →L[ℂ] E) : ex X 0 = 1 := by
  simp [ex, NormedSpace.exp_zero]

omit [CompleteSpace E] in
theorem ex_one (X : E →L[ℂ] E) : ex X 1 = NormedSpace.exp X := by
  simp [ex]

theorem ex_add (X : E →L[ℂ] E) (s t : ℝ) : ex X (s + t) = ex X s * ex X t := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  unfold ex
  rw [Complex.ofReal_add, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left _ |>.smul_right _)

theorem ex_neg_mul (X : E →L[ℂ] E) (s : ℝ) : ex X (-s) * ex X s = 1 := by
  rw [← ex_add, neg_add_cancel, ex_zero]

theorem ex_mul_neg (X : E →L[ℂ] E) (s : ℝ) : ex X s * ex X (-s) = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]

omit [CompleteSpace E] in
theorem ex_neg (X : E →L[ℂ] E) (s : ℝ) : ex (-X) s = ex X (-s) := by
  unfold ex
  rw [Complex.ofReal_neg, neg_smul, smul_neg]

omit [CompleteSpace E] in
theorem ex_comm (X : E →L[ℂ] E) (s : ℝ) : X * ex X s = ex X s * X := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  exact ((Commute.refl X).smul_right _).exp_right

omit [CompleteSpace E] in
theorem ex_comm_of {X Z : E →L[ℂ] E} (h : X * Z = Z * X) (s : ℝ) : ex X s * Z = Z * ex X s := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hc : Commute Z ((s : ℂ) • X) := (Commute.smul_right (show Commute Z X from h.symm) _)
  exact (hc.exp_right).symm

theorem hasDerivAt_ex (X : E →L[ℂ] E) (s : ℝ) : HasDerivAt (ex X) (X * ex X s) s := by
  have h := (hasDerivAt_exp_smul_const' X (s : ℂ)).scomp s Complex.ofRealCLM.hasDerivAt
  refine HasDerivAt.congr_deriv (f := ex X) h ?_
  simp [ex]

theorem hasDerivAt_ex' (X : E →L[ℂ] E) (s : ℝ) : HasDerivAt (ex X) (ex X s * X) s := by
  rw [← ex_comm]
  exact hasDerivAt_ex X s

omit [CompleteSpace E] in
/-- Evaluation of a differentiable family of operators on a differentiable family of vectors. -/
theorem hasDerivAt_op_apply {c : ℝ → E →L[ℂ] E} {c' : E →L[ℂ] E} {w : ℝ → E} {w' : E} {x : ℝ}
    (hc : HasDerivAt c c' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun y => c y (w y)) (c' (w x) + c x w') x := by
  have hb : IsBoundedBilinearMap ℝ fun p : (E →L[ℂ] E) × E => p.1 p.2 :=
    { add_left := fun _ _ _ => rfl
      smul_left := fun _ _ _ => rfl
      add_right := fun A _ _ => map_add A _ _
      smul_right := fun r A y => LinearMapClass.map_smul_of_tower A r y
      bound := ⟨1, one_pos, fun A y => by simpa using A.le_opNorm y⟩ }
  have h := (hb.hasFDerivAt (c x, w x)).comp_hasDerivAt x (HasDerivAt.prodMk hc hw)
  refine HasDerivAt.congr_deriv (f := fun y => c y (w y)) h ?_
  simp [IsBoundedBilinearMap.deriv_apply, add_comm]

theorem hasDerivAt_ex_apply (X : E →L[ℂ] E) (v : E) (s : ℝ) :
    HasDerivAt (fun t => ex X t v) (X (ex X s v)) s := by
  have h := hasDerivAt_op_apply (hasDerivAt_ex X s) (hasDerivAt_const s v)
  refine HasDerivAt.congr_deriv (f := fun t => ex X t v) h ?_
  rw [map_zero, add_zero]
  rfl

theorem continuous_ex_apply (X : E →L[ℂ] E) (v : E) : Continuous fun t => ex X t v :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_ex_apply X v s).continuousAt

/-- Semigroup intertwining: if X D = D X' then exp(sX) D = D exp(sX'). -/
theorem ex_semiconj {X X' D : E →L[ℂ] E} (h : X * D = D * X') (s : ℝ) :
    ex X s * D = D * ex X' s := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hs : SemiconjBy D ((s : ℂ) • X') ((s : ℂ) • X) := by
    change D * ((s : ℂ) • X') = ((s : ℂ) • X) * D
    rw [mul_smul_comm, smul_mul_assoc, h]
  exact (hs.exp_right).symm

/-! ### The energy bound -/

/-- If Re⟨u, Xu⟩ ≤ c‖u‖² then ‖exp(sX)v‖ ≤ e^{cs}‖v‖ for s ≥ 0. -/
theorem ex_apply_le {X : E →L[ℂ] E} {c : ℝ}
    (h : ∀ u : E, (⟪u, X u⟫_ℂ).re ≤ c * ‖u‖ ^ 2) {s : ℝ} (hs : 0 ≤ s) (v : E) :
    ‖ex X s v‖ ≤ Real.exp (c * s) * ‖v‖ := by
  let u : ℝ → E := fun t => ex X t v
  have hu (t : ℝ) : HasDerivAt u (X (u t)) t := hasDerivAt_ex_apply X v t
  have hφ (t : ℝ) : HasDerivAt (fun r => ‖u r‖ ^ 2) (2 * (⟪u t, X (u t)⟫_ℂ).re) t := by
    have h1 := (hu t).inner ℂ (hu t)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have e1 : (fun r => ‖u r‖ ^ 2) = (⇑Complex.reCLM ∘ fun r => ⟪u r, u r⟫_ℂ) := by
      funext r
      simp only [Function.comp_apply, Complex.reCLM_apply]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (u r)
    rw [e1]
    convert h2 using 1
    simp only [Complex.reCLM_apply, Complex.add_re]
    rw [← inner_conj_symm (X (u t)) (u t), Complex.conj_re]
    ring
  let ψ : ℝ → ℝ := fun t => ‖u t‖ ^ 2 * Real.exp (-(2 * c) * t)
  have hψ (t : ℝ) : HasDerivAt ψ
      (2 * (⟪u t, X (u t)⟫_ℂ).re * Real.exp (-(2 * c) * t) +
        ‖u t‖ ^ 2 * (Real.exp (-(2 * c) * t) * (-(2 * c)))) t := by
    have he : HasDerivAt (fun r : ℝ => Real.exp (-(2 * c) * r))
        (Real.exp (-(2 * c) * t) * (-(2 * c))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(2 * c))).exp
    exact (hφ t).mul he
  have hanti : Antitone ψ := by
    apply antitone_of_deriv_nonpos (fun t => (hψ t).differentiableAt)
    intro t
    rw [(hψ t).deriv]
    have h3 := h (u t)
    have h4 : 0 ≤ Real.exp (-(2 * c) * t) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  have h0 := hanti hs
  have hu0 : u 0 = v := by
    change ex X 0 v = v
    rw [ex_zero]
    rfl
  simp only [ψ, hu0, mul_zero, Real.exp_zero, mul_one] at h0
  have h5 : ‖u s‖ ^ 2 ≤ (Real.exp (c * s) * ‖v‖) ^ 2 := by
    have h6 : Real.exp (c * s) ^ 2 * Real.exp (-(2 * c) * s) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show c * s + c * s + -(2 * c) * s = 0 by ring, Real.exp_zero]
    have h7 : 0 < Real.exp (-(2 * c) * s) := Real.exp_pos _
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (Real.exp (c * s))), sq_nonneg ‖u s‖,
      sq_nonneg (Real.exp (c * s)), sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h5

theorem ex_norm_le_of_re {X : E →L[ℂ] E} {c : ℝ}
    (h : ∀ u : E, (⟪u, X u⟫_ℂ).re ≤ c * ‖u‖ ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    ‖ex X s‖ ≤ Real.exp (c * s) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ex_apply_le h hs v

omit [CompleteSpace E] in
theorem re_inner_le_opNorm (X : E →L[ℂ] E) (u : E) : (⟪u, X u⟫_ℂ).re ≤ ‖X‖ * ‖u‖ ^ 2 := by
  refine (re_inner_le_norm (𝕜 := ℂ) u (X u)).trans ?_
  nlinarith [X.le_opNorm u, norm_nonneg u, norm_nonneg (X u)]

theorem ex_norm_le (X : E →L[ℂ] E) {s : ℝ} (hs : 0 ≤ s) : ‖ex X s‖ ≤ Real.exp (‖X‖ * s) :=
  ex_norm_le_of_re (re_inner_le_opNorm X) hs

theorem ex_norm_le_abs (X : E →L[ℂ] E) (s : ℝ) : ‖ex X s‖ ≤ Real.exp (‖X‖ * |s|) := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    exact ex_norm_le X h
  · rw [abs_of_nonpos h, ← neg_neg s, ← ex_neg, neg_neg]
    simpa using ex_norm_le (-X) (neg_nonneg.mpr h)

/-! ### Comparison of two groups and the expansion on a vector -/

/-- Duhamel's comparison in the form of a mean value inequality. -/
theorem ex_sub_ex_le {X Y : E →L[ℂ] E} {s C : ℝ} (hs : 0 ≤ s) (v : E)
    (h : ∀ u ∈ Icc (0 : ℝ) s, ‖ex X (s - u) ((X - Y) (ex Y u v))‖ ≤ C) :
    ‖ex X s v - ex Y s v‖ ≤ C * s := by
  let g : ℝ → E := fun u => ex X (s - u) (ex Y u v)
  have hg (u : ℝ) : HasDerivAt g (-(ex X (s - u) ((X - Y) (ex Y u v)))) u := by
    have h1 : HasDerivAt (fun r : ℝ => ex X (s - r)) (-(ex X (s - u) * X)) u := by
      have h0 := (hasDerivAt_ex' X (s - u)).scomp u ((hasDerivAt_id u).const_sub s)
      exact HasDerivAt.congr_deriv (f := fun r : ℝ => ex X (s - r)) h0 (by simp)
    have h2 := hasDerivAt_op_apply h1 (hasDerivAt_ex_apply Y v u)
    refine HasDerivAt.congr_deriv (f := g) h2 ?_
    simp only [neg_apply, sub_apply, mul_apply_eq_comp, map_sub]
    abel
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun u _ => (hg u).hasDerivWithinAt) (C := C)
    (fun u hu => by rw [norm_neg]; exact h u (Ico_subset_Icc_self hu)) s (right_mem_Icc.mpr hs)
  have e1 : g s = ex Y s v := by
    change ex X (s - s) (ex Y s v) = _
    rw [sub_self, ex_zero]
    rfl
  have e0 : g 0 = ex X s v := by
    change ex X (s - 0) (ex Y 0 v) = _
    rw [sub_zero, ex_zero]
    rfl
  rw [e1, e0, sub_zero, norm_sub_rev] at hb
  exact hb

/-- Second-order expansion of exp(sX)w with the remainder controlled along the orbit. -/
theorem ex_taylor2 {X : E →L[ℂ] E} {s C : ℝ} (hs : 0 ≤ s) (w : E)
    (h : ∀ u ∈ Icc (0 : ℝ) s, ‖ex X u (X (X w))‖ ≤ C) :
    ‖ex X s w - w - s • X w‖ ≤ C * s * s := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr hs))
  let g₂ : ℝ → E := fun u => ex X u (X w) - X w
  have hg₂ (u : ℝ) : HasDerivAt g₂ (ex X u (X (X w))) u := by
    have h1 := (hasDerivAt_ex_apply X (X w) u).sub_const (X w)
    refine HasDerivAt.congr_deriv (f := g₂) h1 ?_
    change (X * ex X u) (X w) = (ex X u * X) (X w)
    rw [ex_comm]
  have hb₂ : ∀ u ∈ Icc (0 : ℝ) s, ‖g₂ u‖ ≤ C * s := by
    intro u hu
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g₂)
      (fun r _ => (hg₂ r).hasDerivWithinAt) (C := C)
      (fun r hr => h r ⟨hr.1, hr.2.le.trans hu.2⟩) u (right_mem_Icc.mpr hu.1)
    have e0 : g₂ 0 = 0 := by
      change ex X 0 (X w) - X w = 0
      rw [ex_zero]
      exact sub_self _
    rw [e0, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hu.2 hC)
  let g₁ : ℝ → E := fun u => ex X u w - w - u • X w
  have hg₁ (u : ℝ) : HasDerivAt g₁ (g₂ u) u := by
    have h1 := ((hasDerivAt_ex_apply X w u).sub_const w).sub ((hasDerivAt_id u).smul_const (X w))
    refine HasDerivAt.congr_deriv (f := g₁) h1 ?_
    change (X * ex X u) w - (1 : ℝ) • X w = (ex X u * X) w - X w
    rw [ex_comm, one_smul]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g₁)
    (fun r _ => (hg₁ r).hasDerivWithinAt) (C := C * s)
    (fun r hr => hb₂ r (Ico_subset_Icc_self hr)) s (right_mem_Icc.mpr hs)
  have e0 : g₁ 0 = 0 := by
    change ex X 0 w - w - (0 : ℝ) • X w = 0
    rw [ex_zero, zero_smul, sub_zero]
    exact sub_self _
  rw [e0, sub_zero, sub_zero] at hb
  exact hb

/-- An eigenvector of the generator is an eigenvector of the group. -/
theorem ex_eigen {X : E →L[ℂ] E} {v : E} {a : ℝ} (h : X v = (a : ℂ) • v) (s : ℝ) :
    ex X s v = ((Real.exp (s * a) : ℝ) : ℂ) • v := by
  let w : ℝ → E := fun u => ((Real.exp (u * a) : ℝ) : ℂ) • v
  let g : ℝ → E := fun u => ex X (s - u) (w u)
  have hw (u : ℝ) : HasDerivAt w (((Real.exp (u * a) * a : ℝ) : ℂ) • v) u := by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (r * a)) (Real.exp (u * a) * a) u := by
      have h0 := ((hasDerivAt_id u).mul_const a).exp
      exact HasDerivAt.congr_deriv (f := fun r : ℝ => Real.exp (r * a)) h0 (by simp)
    exact h1.ofReal_comp.smul_const v
  have hg (u : ℝ) : HasDerivAt g 0 u := by
    have h1 : HasDerivAt (fun r : ℝ => ex X (s - r)) (-(ex X (s - u) * X)) u := by
      have h0 := (hasDerivAt_ex' X (s - u)).scomp u ((hasDerivAt_id u).const_sub s)
      exact HasDerivAt.congr_deriv (f := fun r : ℝ => ex X (s - r)) h0 (by simp)
    have h2 := hasDerivAt_op_apply h1 (hw u)
    refine HasDerivAt.congr_deriv (f := g) h2 ?_
    have e : X (w u) = ((Real.exp (u * a) * a : ℝ) : ℂ) • v := by
      change X (((Real.exp (u * a) : ℝ) : ℂ) • v) = _
      rw [map_smul, h, smul_smul, ← Complex.ofReal_mul]
    change -(ex X (s - u) (X (w u))) + ex X (s - u) (((Real.exp (u * a) * a : ℝ) : ℂ) • v) = 0
    rw [e, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) s 0
  have e1 : g s = ((Real.exp (s * a) : ℝ) : ℂ) • v := by
    change ex X (s - s) (((Real.exp (s * a) : ℝ) : ℂ) • v) = _
    rw [sub_self, ex_zero]
    rfl
  have e0 : g 0 = ex X s v := by
    change ex X (s - 0) (((Real.exp (0 * a) : ℝ) : ℂ) • v) = _
    rw [sub_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [← e0, ← hc, e1]

/-! ### Conjugation by the group -/

/-- The operator Y transported by exp(σX). -/
def cj (X Y : E →L[ℂ] E) (σ : ℝ) : E →L[ℂ] E := ex X σ * Y * ex X (-σ)

omit [CompleteSpace E] in
theorem cj_zero (X Y : E →L[ℂ] E) : cj X Y 0 = Y := by
  simp [cj, ex_zero]

omit [CompleteSpace E] in
theorem cj_add (X Y Z : E →L[ℂ] E) (σ : ℝ) : cj X (Y + Z) σ = cj X Y σ + cj X Z σ := by
  simp only [cj, mul_add, add_mul]

theorem cj_comm {X Z : E →L[ℂ] E} (h : X * Z = Z * X) (σ : ℝ) : cj X Z σ = Z := by
  rw [cj, ex_comm_of h, mul_assoc, ex_mul_neg, mul_one]

theorem hasDerivAt_cj (X Y : E →L[ℂ] E) (σ : ℝ) :
    HasDerivAt (cj X Y) (cj X (X * Y - Y * X) σ) σ := by
  have h1 : HasDerivAt (fun r : ℝ => ex X (-r)) (-(X * ex X (-σ))) σ := by
    have h0 := (hasDerivAt_ex X (-σ)).scomp σ (hasDerivAt_neg σ)
    exact HasDerivAt.congr_deriv (f := fun r : ℝ => ex X (-r)) h0 (by simp)
  have h2 := ((hasDerivAt_ex' X σ).mul_const Y).mul h1
  refine HasDerivAt.congr_deriv (f := cj X Y) h2 ?_
  simp only [cj, mul_sub, sub_mul, mul_neg, mul_assoc]
  abel

/-- First-order bound with a right factor D. -/
theorem cj_sub_le {X Y D : E →L[ℂ] E} {C t : ℝ} (ht : 0 ≤ t)
    (h : ∀ σ ∈ Icc (0 : ℝ) t, ‖cj X (X * Y - Y * X) σ * D‖ ≤ C) :
    ‖(cj X Y t - Y) * D‖ ≤ C * t := by
  let g : ℝ → E →L[ℂ] E := fun σ => cj X Y σ * D
  have hg (σ : ℝ) : HasDerivAt g (cj X (X * Y - Y * X) σ * D) σ := (hasDerivAt_cj X Y σ).mul_const D
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun r _ => (hg r).hasDerivWithinAt) (C := C)
    (fun r hr => h r (Ico_subset_Icc_self hr)) t (right_mem_Icc.mpr ht)
  have e : g t - g 0 = (cj X Y t - Y) * D := by
    change cj X Y t * D - cj X Y 0 * D = _
    rw [cj_zero, sub_mul]
  rw [e, sub_zero] at hb
  exact hb

/-- Second-order bound with a right factor D. -/
theorem cj_taylor2 {X Y D : E →L[ℂ] E} {C : ℝ}
    (h : ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖cj X (X * (X * Y - Y * X) - (X * Y - Y * X) * X) σ * D‖ ≤ C) :
    ‖(cj X Y 1 - Y - (X * Y - Y * X)) * D‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one))
  let K := X * Y - Y * X
  let g : ℝ → E →L[ℂ] E := fun σ => (cj X Y σ - Y - σ • K) * D
  have hg (σ : ℝ) : HasDerivAt g ((cj X K σ - K) * D) σ := by
    have h1 := (((hasDerivAt_cj X Y σ).sub_const Y).sub
      ((hasDerivAt_id σ).smul_const K)).mul_const D
    refine HasDerivAt.congr_deriv (f := g) h1 ?_
    rw [one_smul]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun r _ => (hg r).hasDerivWithinAt) (C := C)
    (fun r hr => by
      have h2 := cj_sub_le (X := X) (Y := K) (D := D) (C := C) (t := r) hr.1
        (fun σ hσ => h σ ⟨hσ.1, hσ.2.trans hr.2.le⟩)
      exact h2.trans (by nlinarith [hr.2])) 1 (right_mem_Icc.mpr zero_le_one)
  have e1 : g 1 = (cj X Y 1 - Y - K) * D := by
    change (cj X Y 1 - Y - (1 : ℝ) • K) * D = _
    rw [one_smul]
  have e0 : g 0 = 0 := by
    change (cj X Y 0 - Y - (0 : ℝ) • K) * D = 0
    rw [cj_zero, zero_smul, sub_self, sub_zero, zero_mul]
  rw [e1, e0, sub_zero, sub_zero, mul_one] at hb
  exact hb

/-- Third-order bound, where the double commutator is the sum of an
operator Z commuting with X and a remainder R controlled after D. -/
theorem cj_taylor3 {X Y D Z R : E →L[ℂ] E} {C₀ C₁ : ℝ}
    (hsplit : X * (X * Y - Y * X) - (X * Y - Y * X) * X = Z + R) (hZ : X * Z = Z * X)
    (h₀ : ∀ σ ∈ Icc (0 : ℝ) 1, ‖cj X R σ * D‖ ≤ C₀) (h₁ : ‖R * D‖ ≤ C₁) :
    ‖(cj X Y 1 - Y - (X * Y - Y * X) -
        (1 / 2 : ℝ) • (X * (X * Y - Y * X) - (X * Y - Y * X) * X)) * D‖ ≤ C₀ + C₁ := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h₀ 0 (left_mem_Icc.mpr zero_le_one))
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans h₁
  let K := X * Y - Y * X
  let K₂ := X * K - K * X
  let h₁f : ℝ → E →L[ℂ] E := fun σ => (cj X K σ - K - σ • K₂) * D
  have hh (σ : ℝ) : HasDerivAt h₁f ((cj X R σ - R) * D) σ := by
    have h1 := (((hasDerivAt_cj X K σ).sub_const K).sub
      ((hasDerivAt_id σ).smul_const K₂)).mul_const D
    refine HasDerivAt.congr_deriv (f := h₁f) h1 ?_
    have e : cj X (X * K - K * X) σ = Z + cj X R σ := by
      change cj X (X * (X * Y - Y * X) - (X * Y - Y * X) * X) σ = _
      rw [hsplit, cj_add, cj_comm hZ]
    have e2 : K₂ = Z + R := hsplit
    rw [e, one_smul, e2]
    congr 1
    abel
  have hhb : ∀ σ ∈ Icc (0 : ℝ) 1, ‖h₁f σ‖ ≤ C₀ + C₁ := by
    intro σ hσ
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := h₁f)
      (fun r _ => (hh r).hasDerivWithinAt) (C := C₀ + C₁)
      (fun r hr => by
        rw [sub_mul]
        exact (norm_sub_le _ _).trans (add_le_add (h₀ r ⟨hr.1, hr.2.le.trans hσ.2⟩) h₁))
      σ (right_mem_Icc.mpr hσ.1)
    have e0 : h₁f 0 = 0 := by
      change (cj X K 0 - K - (0 : ℝ) • K₂) * D = 0
      rw [cj_zero, zero_smul, sub_self, sub_zero, zero_mul]
    rw [e0, sub_zero, sub_zero] at hb
    exact hb.trans (by nlinarith [hσ.2])
  let g : ℝ → E →L[ℂ] E := fun σ => (cj X Y σ - Y - σ • K - (σ ^ 2 / 2) • K₂) * D
  have hg (σ : ℝ) : HasDerivAt g (h₁f σ) σ := by
    have hq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) σ σ :=
      HasDerivAt.congr_deriv (f := fun y : ℝ => y ^ 2 / 2)
        (((hasDerivAt_id σ).pow 2).div_const 2) (by simp)
    have h1 := ((((hasDerivAt_cj X Y σ).sub_const Y).sub
      ((hasDerivAt_id σ).smul_const K)).sub (hq.smul_const K₂)).mul_const D
    refine HasDerivAt.congr_deriv (f := g) h1 ?_
    rw [one_smul]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun r _ => (hg r).hasDerivWithinAt) (C := C₀ + C₁)
    (fun r hr => hhb r (Ico_subset_Icc_self hr)) 1 (right_mem_Icc.mpr zero_le_one)
  have e1 : g 1 = (cj X Y 1 - Y - K - (1 / 2 : ℝ) • K₂) * D := by
    change (cj X Y 1 - Y - (1 : ℝ) • K - ((1 : ℝ) ^ 2 / 2) • K₂) * D = _
    rw [one_smul, one_pow]
  have e0 : g 0 = 0 := by
    change (cj X Y 0 - Y - (0 : ℝ) • K - ((0 : ℝ) ^ 2 / 2) • K₂) * D = 0
    rw [cj_zero]
    simp
  rw [e1, e0, sub_zero, sub_zero, mul_one] at hb
  exact hb

end Pendulum.Sphere
