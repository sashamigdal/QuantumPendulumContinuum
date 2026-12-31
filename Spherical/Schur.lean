module

public import Spherical.Variations

/-!
# The cosine contraction and the sign of the bounded potential

Split the energy of degree l in proportions (l+1)/(2l+1) and l/(2l+1).
The product of the upper share in one degree and the lower share in
the next bounds the square of their Jacobi coefficient. Weighted
Cauchy–Schwarz on each row then controls the full infinite sum.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open scoped InnerProductSpace

private def share (i : ℕ) : ℝ := ((i.sqrt:ℝ)+1)/(2*i.sqrt+1)

private theorem share_pos (i : ℕ) : 0 < share i := by unfold share; positivity

private theorem share_le (i : ℕ) : share i ≤ 1 := by
  unfold share
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i.sqrt]

private theorem share_coeff (i : ℕ) :
    coeff i^2 ≤ share i * (1 - share (up i)) := by
  rw [coeff_sq, share, share, up_sqrt, Nat.cast_succ]
  field_simp
  linarith [sq_nonneg (magnetic i), show 0 ≤ (i.sqrt:ℝ) * magnetic i ^ 2 by positivity]

private theorem weighted_sq {a b t X Y : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hY : 0 ≤ Y)
    (ha : a^2 ≤ t * X) (hb : b^2 ≤ (1-t) * Y) : (a+b)^2 ≤ X + Y := by
  rcases ht'.eq_or_lt with he | he
  · subst t
    have h : b = 0 := by nlinarith
    rw [h]
    linarith
  · apply le_of_mul_le_mul_left _ (mul_pos ht (sub_pos.mpr he))
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hb ht.le, sq_nonneg ((1-t)*a-t*b)]

private def outgoing (v : Modes) (i : ℕ) : ℝ := share i * ‖v i‖^2
private def incoming (v : Modes) (i : ℕ) : ℝ := (1-share i) * ‖v i‖^2
private def lifted (v : Modes) (i : ℕ) : ℝ := ‖raise v i‖^2 / (1-share i)

private theorem lifted_nonneg (v : Modes) (i : ℕ) : 0 ≤ lifted v i :=
  div_nonneg (sq_nonneg _) (sub_nonneg.mpr (share_le _))

private theorem lifted_le (v : Modes) (i : ℕ) : lifted v (up i) ≤ outgoing v i := by
  have ht : 0 < 1 - share (up i) := by
    rw [share, up_sqrt, Nat.cast_succ, sub_pos, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i.sqrt]
  rw [lifted, raise_up, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _),
    mul_pow, div_le_iff₀ ht, outgoing]
  linarith [mul_le_mul_of_nonneg_right (share_coeff i) (sq_nonneg ‖v i‖)]

private theorem lifted_edge (v : Modes) (i : ℕ) (hi : i ∉ Set.range up) : lifted v i = 0 := by
  simp [lifted, raise_edge v i hi]

private theorem row_sq (v : Modes) (i : ℕ) :
    ‖latitude v i‖^2 ≤ incoming v (up i) + lifted v i := by
  change ‖lower v i + raise v i‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  apply weighted_sq (share_pos i) (share_le i) (lifted_nonneg _ _)
  · rw [lower_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _),
      mul_pow, incoming, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (share_coeff i) (sq_nonneg _)
  · by_cases hi : i ∈ Set.range up
    · obtain ⟨j,rfl⟩ := hi
      have ht : 0 < 1 - share (up j) := by
        rw [share, up_sqrt, Nat.cast_succ, sub_pos, div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j.sqrt]
      rw [lifted, mul_div_cancel₀ _ ht.ne']
    · simp [raise_edge v i hi, lifted_edge _ _ hi]

/-- The cosine multiplier is contractive on the entire Hilbert space. -/
theorem latitude_contraction : ‖latitude‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ho : Summable (outgoing v) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (share_pos i).le (sq_nonneg _))
      (fun i => mul_le_of_le_one_left (sq_nonneg _) (share_le i)) (parseval v).summable
  have hi : Summable (incoming v) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (sub_nonneg.mpr (share_le i)) (sq_nonneg _))
      (fun i => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (share_pos i).le))
      (parseval v).summable
  have hr : Summable (lifted v ∘ up) :=
    Summable.of_nonneg_of_le (fun _ => lifted_nonneg _ _) (lifted_le v) ho
  have hr' : Summable (lifted v) := (up_injective.summable_iff (lifted_edge v)).mp hr
  have hin : Summable (fun i => incoming v (up i)) := hi.comp_injective up_injective
  have he : ∑' i, lifted v i ≤ ∑' i, outgoing v i := by
    rw [← up_injective.tsum_eq (f := lifted v)
      (fun i hi => by_contra fun h => hi (lifted_edge _ _ h))]
    exact hr.tsum_le_tsum (lifted_le v) ho
  have he' : ∑' i, incoming v (up i) ≤ ∑' i, incoming v i :=
    Summable.tsum_le_tsum_of_inj up up_injective
      (fun i _ => mul_nonneg (sub_nonneg.mpr (share_le i)) (sq_nonneg _))
      (fun _ => le_rfl) hin hi
  rw [← (parseval _).tsum_eq, ← (parseval v).tsum_eq]
  refine ((parseval _).summable.tsum_le_tsum (row_sq v) (hin.add hr')).trans ?_
  rw [hin.tsum_add hr']
  refine (add_le_add he' he).trans_eq ?_
  rw [← hi.tsum_add ho]
  exact tsum_congr fun i => by unfold incoming outgoing; ring

theorem latitude_selfAdjoint : IsSelfAdjoint latitude := latitude_adjoint

theorem potential_selfAdjoint (b : ℝ) : IsSelfAdjoint (potential b) := by
  have h : IsSelfAdjoint (1:Op) := by simp [IsSelfAdjoint]
  apply IsSelfAdjoint.smul _ (h.sub (latitude_selfAdjoint.pow 2))
  simp [IsSelfAdjoint]

private theorem square_inner (v : Modes) :
    ⟪v, latitude (latitude v)⟫_ℂ = ⟪latitude v, latitude v⟫_ℂ := by
  rw [← adjoint_inner_left, latitude_adjoint]

theorem potential_quadratic (b : ℝ) (v : Modes) :
    ⟪v, potential b v⟫_ℂ = ((-(b^2)/16 * (‖v‖^2 - ‖latitude v‖^2) : ℝ):ℂ) := by
  rw [potential, smul_apply, inner_smul_right, sq latitude, sub_apply, mul_apply_eq_comp]
  change _ * ⟪v, v - latitude (latitude v)⟫_ℂ = _
  rw [inner_sub_right, square_inner, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem potential_nonpos (b : ℝ) (v : Modes) :
    (⟪v, potential b v⟫_ℂ).re ≤ 0 := by
  rw [potential_quadratic, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (contraction latitude_contraction _) 2))

theorem potential_norm (b : ℝ) : ‖potential b‖ ≤ b^2/16 := by
  have h : ‖1-latitude^2‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    change ‖v - latitude (latitude v)‖ ≤ ‖v‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ), square_inner, inner_self_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (contraction latitude_contraction (latitude v)) 2,
      sq_nonneg ‖latitude v‖]
  rw [potential, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) h).trans_eq ?_
  simp [norm_pow, sq_abs]

end Pendulum.Spherical
