module

public import Spherical.Latitude
import Mathlib.Tactic.NoncommRing

/-!
# Uniform estimates for the commutators of the step and cosine

Multiplication by cos θ connects only neighboring angular degrees. Its
commutator with the free step therefore contains first differences of
Legendre multipliers. Commuting again introduces second differences and
a diagonal term in which the two adjacent Jacobi coefficients cancel.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open scoped InnerProductSpace

theorem coeff_balance (i : ℕ) :
    (2*(i.sqrt:ℝ)+3)*coeff i^2 - (2*(i.sqrt:ℝ)-1)*downSq i = 1 := by
  have hn : 2*(i.sqrt:ℝ)-1 ≠ 0 := by
    by_cases h : i.sqrt = 0
    · simp [h]
    · have : (1:ℝ) ≤ i.sqrt := by exact_mod_cast (show 1 ≤ i.sqrt by omega)
      linarith
  rw [coeff_sq, downSq]
  field_simp
  ring

theorem coeff_diff (i : ℕ) :
    |downSq i - coeff i^2| * ((i.sqrt:ℝ)+1) ≤ 3 := by
  have ⟨h₁,h₂⟩ := downSq_bounds i
  have hh : ((i.sqrt:ℝ)+1) ≤ 2*i.sqrt+3 := by linarith [Nat.cast_nonneg (α := ℝ) i.sqrt]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (by positivity : 0 < 2*(i.sqrt:ℝ)+3), ← abs_mul]
  exact abs_le.mpr ⟨by linarith [coeff_balance i], by linarith [coeff_balance i]⟩

theorem basis_inner (i : ℕ) (v : Modes) : ⟪basis i, v⟫_ℂ = v i := by
  simp [basis, lp.inner_single_left, RCLike.inner_apply]

theorem raise_up (v : Modes) (i : ℕ) :
    raise v (up i) = (coeff i:ℂ) * v i := by
  rw [← basis_inner, raise, adjoint_inner_right, lower_basis_up, inner_smul_left, basis_inner]
  simp

theorem raise_edge (v : Modes) (i : ℕ) (h : ¬ ∃ j, up j = i) : raise v i = 0 := by
  rw [← basis_inner, raise, adjoint_inner_right, lower_basis_edge _ h, inner_zero_left]

theorem step_basis (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) (i : ℕ) :
    step δ (basis i) = (p i.sqrt δ:ℂ) • basis i := by
  apply lp.ext
  funext j
  change step δ (basis i) j = (p i.sqrt δ:ℂ) * basis i j
  rw [step_apply δ hδ hd]
  by_cases h : j = i
  · subst j; rfl
  · rw [basis, lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

theorem step_adjoint (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4) : adjoint (step δ) = step δ := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rw [← basis_inner, adjoint_inner_right, step_basis δ hδ hd, inner_smul_left, basis_inner,
    step_apply δ hδ hd]
  simp

def diff (δ : ℝ) (l : ℕ) : ℝ := p (l+1) δ - p l δ

def first (δ : ℝ) : Op := lower * step δ - step δ * lower

variable (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ Real.pi/4)
include hδ hd

theorem first_apply (v : Modes) (i : ℕ) :
    first δ v i = ((coeff i * diff δ i.sqrt : ℝ) : ℂ) * v (up i) := by
  change lower (step δ v) i - step δ (lower v) i = _
  rw [lower_apply, step_apply δ hδ hd, step_apply δ hδ hd, lower_apply, up_sqrt,
    diff, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private theorem comm :
    latitude * step δ - step δ * latitude = first δ - adjoint (first δ) := by
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  rw [latitude, first, map_sub, hm, hm, step_adjoint δ hδ hd, raise]
  noncomm_ring

private theorem first_norm : ‖first δ‖ ≤ 2*δ := by
  refine norm_of_coord_bound _ up up_injective _ (by positivity) fun v i => ?_
  rw [first_apply δ hδ hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (coeff_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (coeff_le i)).trans (p_diff _ δ hδ hd).1)
    (norm_nonneg _)

theorem latitude_first : ‖latitude * step δ - step δ * latitude‖ ≤ 4*δ := by
  rw [comm δ hδ hd]
  exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map]; linarith [first_norm δ hδ hd])

private theorem mixed_norm : ‖first δ * step δ - step δ * first δ‖ ≤ 4*δ^2 := by
  refine norm_of_coord_bound _ up up_injective _ (by positivity) fun v i => ?_
  have he : ((first δ * step δ - step δ * first δ) v) i =
      ((coeff i * diff δ i.sqrt ^ 2 : ℝ) : ℂ) * v (up i) := by
    change first δ (step δ v) i - step δ (first δ v) i = _
    rw [first_apply δ hδ hd, step_apply δ hδ hd, step_apply δ hδ hd, first_apply δ hδ hd,
      up_sqrt, diff, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (coeff_nonneg _)
    (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (sq_nonneg _) (coeff_le _)).trans ?_) (norm_nonneg _)
  unfold diff
  linarith [pow_le_pow_left₀ (abs_nonneg _) (p_diff i.sqrt δ hδ hd).1 2,
    sq_abs (p (i.sqrt+1) δ - p i.sqrt δ)]

theorem latitude_mixed :
    ‖(latitude * step δ - step δ * latitude) * step δ -
      step δ * (latitude * step δ - step δ * latitude)‖ ≤ 8*δ^2 := by
  let F := first δ * step δ - step δ * first δ
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  have he : (latitude * step δ - step δ * latitude) * step δ -
      step δ * (latitude * step δ - step δ * latitude) = F + adjoint F := by
    unfold F
    rw [comm δ hδ hd, map_sub, hm, hm, step_adjoint δ hδ hd]
    noncomm_ring
  have hh : ‖F‖ ≤ 4*δ^2 := mixed_norm δ hδ hd
  rw [he]
  exact (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map]; linarith)

private theorem lower_norm2 : ‖lower * first δ - first δ * lower‖ ≤ 3*δ^2 := by
  refine norm_of_coord_bound _ (up ∘ up) (up_injective.comp up_injective) _ (by positivity)
    fun v i => ?_
  have he : ((lower * first δ - first δ * lower) v) i =
      ((coeff i * coeff (up i) * (diff δ (i.sqrt+1) - diff δ i.sqrt) : ℝ) : ℂ) * v (up (up i)) := by
    change lower (first δ v) i - first δ (lower v) i = _
    rw [lower_apply, first_apply δ hδ hd, first_apply δ hδ hd, lower_apply, up_sqrt]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (coeff_nonneg _) (coeff_nonneg _))]
  have hh : coeff i * coeff (up i) ≤ 1 :=
    (mul_le_of_le_one_left (coeff_nonneg _) (coeff_le i)).trans (coeff_le _)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hh).trans (p_diff2 _ δ hδ hd)) (norm_nonneg _)

omit hδ hd in
def drift (δ : ℝ) (i : ℕ) : ℝ :=
  downSq i * diff δ (i.sqrt-1) - coeff i^2 * diff δ i.sqrt

private theorem drift_bound (i : ℕ) : |drift δ i| ≤ 6*δ^2 := by
  have he : drift δ i = downSq i * (diff δ (i.sqrt-1) - diff δ i.sqrt) +
      (downSq i - coeff i^2) * diff δ i.sqrt := by unfold drift; ring
  have hdif : |diff δ (i.sqrt-1) - diff δ i.sqrt| ≤ 3*δ^2 := by
    rw [abs_sub_comm]
    cases i.sqrt with
    | zero => simp; positivity
    | succ l => exact p_diff2 l δ hδ hd
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (downSq_bounds i).2).trans hdif
  have h₂ := mul_le_mul_of_nonneg_left (show |diff δ i.sqrt| ≤ ((i.sqrt:ℝ)+1)*δ^2
    from (p_diff i.sqrt δ hδ hd).2) (abs_nonneg (downSq i - coeff i^2))
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (downSq_bounds _).1]
  linarith [mul_le_mul_of_nonneg_right (coeff_diff i) (sq_nonneg δ)]

theorem drift_apply (v : Modes) (i : ℕ) :
    (raise * first δ - first δ * raise) v i = (drift δ i : ℂ) * v i := by
  change raise (first δ v) i - first δ (raise v) i = _
  rw [first_apply δ hδ hd, raise_up]
  by_cases h : ∃ j, up j = i
  · obtain ⟨j,rfl⟩ := h
    rw [raise_up, first_apply δ hδ hd, drift, downSq_up, up_sqrt, Nat.add_sub_cancel]
    push_cast
    ring
  · rw [raise_edge _ i h, drift, downSq_edge _ h]
    push_cast
    ring

private theorem raise_norm2 : ‖raise * first δ - first δ * raise‖ ≤ 6*δ^2 := by
  refine norm_of_coord_bound _ id Function.injective_id _ (by positivity) fun v i => ?_
  rw [drift_apply δ hδ hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (drift_bound δ hδ hd i) (norm_nonneg _)

theorem latitude_second :
    ‖latitude * (latitude * step δ - step δ * latitude) -
      (latitude * step δ - step δ * latitude) * latitude‖ ≤ 32*δ^2 := by
  let D := lower * first δ - first δ * lower
  let E := raise * first δ - first δ * raise
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  have he : latitude * (latitude * step δ - step δ * latitude) -
      (latitude * step δ - step δ * latitude) * latitude = D + E + adjoint (D + E) := by
    rw [comm δ hδ hd, latitude]
    unfold D E raise
    rw [map_add, map_sub, map_sub, hm, hm, hm, hm, adjoint_adjoint]
    noncomm_ring
  have h₁ : ‖D‖ ≤ 3*δ^2 := lower_norm2 δ hδ hd
  have h₂ : ‖E‖ ≤ 6*δ^2 := raise_norm2 δ hδ hd
  rw [he]
  exact (norm_add_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    linarith [norm_add_le D E, sq_nonneg δ])

end Pendulum.Spherical
