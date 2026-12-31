module

public import Spherical.Orthogonal

/-!
# The spherical harmonic addition formula

Rotation of a degree-l mode expands in the finite family of modes of
the same degree. The change of frame is unitary, so their reproducing
kernel can be evaluated with one argument at the pole.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped RealInnerProductSpace ComplexConjugate

private theorem angle_coords (x y : Point) :
    ∃ (δ : ℝ) (u : Circle), y = act (frame x) (polar δ u) ∧
      ⟪x.val, y.val⟫ = Real.cos δ := by
  obtain ⟨δ,u,h⟩ := exists_polar (act (frame x)⁻¹ y)
  have h' := congrArg (act (frame x)) h
  rw [← act_mul, mul_inv_cancel, act_one] at h'
  refine ⟨δ,u,h',?_⟩
  rw [h']
  exact neighbor_inner x δ u

private theorem leg_cos (l : ℕ) (δ : ℝ) :
    leg l ((1 - Real.cos δ) / 2) = p l δ := by
  rw [p, cos_half_eq, show (1 - (1 - 2 * Real.sin (δ / 2)^2)) / 2 =
    Real.sin (δ / 2)^2 by ring]

private theorem p_bound_all (l : ℕ) (δ : ℝ) : ‖(p l δ : ℂ)‖ ≤ 1 := by
  have h := circle_null_mean δ 1 Complex.I 0 (by simp) l
  simp only [one_pow, mul_one, zero_mul, add_zero] at h
  rw [← h]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ ?_)).trans (by simp)
  intro u
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    one_mul, zero_mul, sub_zero, add_zero, zero_add]
  have hu : (u:ℂ).re^2 + (u:ℂ).im^2 = 1 := by
    simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe u
  nlinarith only [Real.sin_sq_add_cos_sq δ,
    mul_nonneg (sq_nonneg (Real.sin δ)) (show 0 ≤ 1 - (u:ℂ).re^2 by
      nlinarith [sq_nonneg (u:ℂ).im])]

/-- The zonal polynomial is bounded by one even when the two points coincide
or are antipodal. -/
theorem addition_bound (l : ℕ) (x y : Point) :
    ‖(leg l ((1-⟪x.val,y.val⟫)/2) : ℂ)‖ ≤ 1 := by
  obtain ⟨δ,_,_,h⟩ := angle_coords x y
  rw [h, leg_cos]
  exact p_bound_all l δ

private theorem raw_north (l j : ℕ) :
    raw l j (height north) (horizontal north) = if j = l then (2:ℂ)^l else 0 := by
  have hz : height north = 1 := by simp [height, north, axis, EuclideanSpace.single]
  have hw : horizontal north = 0 := by
    norm_num [horizontal, north, axis, EuclideanSpace.single, PiLp.single_apply]
  simp [hz, hw, raw, quad, mul_pow, ← map_pow, Polynomial.coeff_X_pow]

private theorem central_sq (l : ℕ) :
    conj (mode (l*l+l) north) * mode (l*l+l) north = (2*l+1 : ℂ) := by
  rw [mode_index l l (by omega), raw_north]
  simp only [↓reduceIte, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat, ← sq]
  have h : (rawNorm l l)^2 * (2*l+1:ℝ) = ((2:ℝ)^l)^2 := by
    rw [rawNorm, Real.sq_sqrt (by positivity), show 2*l-l = l by omega,
      ← pow_mul, mul_comm l 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    field_simp
  rw [div_pow, div_eq_iff (by exact_mod_cast (pow_ne_zero 2 (rawNorm_pos l l).ne')), mul_comm]
  exact_mod_cast h.symm

private theorem central_polar (l : ℕ) (δ : ℝ) (u : Circle) :
    mode (l*l+l) (polar δ u) = mode (l*l+l) (polar δ 1) := by
  rw [mode_index l l (by omega), mode_index l l (by omega), height_polar, horizontal_polar,
    height_polar, horizontal_polar, Circle.coe_one, mul_one, mul_comm (Real.sin δ : ℂ),
    raw_rotate l l _ _ _ (unit_circle_mul u), ← mul_pow, unit_circle_mul, one_pow, one_mul]

private def overlap (g : Frame) (i j : ℕ) : ℂ :=
  ∫ x, conj (mode i x) * mode j (act g x) ∂uniform

private theorem overlap_inv (g : Frame) (i j : ℕ) :
    conj (overlap g⁻¹ i j) = overlap g j i := by
  rw [overlap, ← integral_conj, ← uniform_act g _ (by fun_prop)]
  simp only [← act_mul, inv_mul_cancel, act_one, map_mul, starRingEnd_self_apply, overlap,
    mul_comm]

private theorem mode_expansion (g : Frame) (l j : ℕ) (hj : j ∈ Finset.range (2*l+1))
    (x : Point) :
    mode (l*l+j) (act g x) =
      ∑ k ∈ Finset.range (2*l+1), overlap g (l*l+k) (l*l+j) * mode (l*l+k) x := by
  let f : C(Point,ℂ) := ⟨fun z => mode (l*l+j) (act g z), by fun_prop⟩
  have hf (δ : ℝ) (z : Point) : average δ f z = (p l δ : ℂ) * f z := by
    have hh := average_mode δ (l*l+j) (act g z)
    rw [average_act, Nat.sqrt_add_eq l (show j ≤ l+l by simp only [Finset.mem_range] at hj; omega)]
      at hh
    exact hh
  let a (k : ℕ) := overlap g (l*l+k) (l*l+j)
  have he : f = ∑ k ∈ Finset.range (2*l+1), a k • mode (l*l+k) := by
    apply sub_eq_zero.mp
    apply mode_separates
    intro i
    rw [← includeC_inner, map_sub, inner_sub_right, map_sum, inner_sum, includeC_inner]
    simp only [map_smul, inner_smul_right, includeC_inner, mode_inner]
    by_cases hi : i.sqrt = l
    · have heq : i = l*l + slot i := by
        rw [← hi, slot, Nat.add_sub_of_le (Nat.sqrt_le i)]
      have hk : slot i ∈ Finset.range (2*l+1) := by
        rw [Finset.mem_range, ← hi]
        exact Nat.lt_succ_of_le (slot_bound i)
      rw [Finset.sum_eq_single_of_mem (slot i) hk]
      · simp only [heq.symm, ↓reduceIte, mul_one, a]
        exact sub_eq_zero.mpr rfl
      · intro k _ hne
        have hne' : i ≠ l*l+k := by omega
        simp [hne']
    · rw [mode_perp i l hi f hf]
      refine sub_eq_zero.mpr (Finset.sum_eq_zero ?_).symm
      intro k hk
      have hne : i ≠ l*l+k := by
        intro h
        rw [h, Nat.sqrt_add_eq l (show k ≤ l+l by simp only [Finset.mem_range] at hk; omega)] at hi
        exact hi rfl
      simp [hne]
  have hx := DFunLike.congr_fun he x
  simp only [sum_apply, smul_apply, smul_eq_mul] at hx
  exact hx

private theorem kernel_move (g : Frame) (l : ℕ) (x y : Point) :
    (∑ j ∈ Finset.range (2*l+1), conj (mode (l*l+j) x) * mode (l*l+j) (act g y)) =
      ∑ k ∈ Finset.range (2*l+1), conj (mode (l*l+k) (act g⁻¹ x)) * mode (l*l+k) y := by
  calc
    _ = ∑ j ∈ Finset.range (2*l+1), ∑ k ∈ Finset.range (2*l+1),
          conj (mode (l*l+j) x) * (overlap g (l*l+k) (l*l+j) * mode (l*l+k) y) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mode_expansion g l j hj, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mode_expansion g⁻¹ l k hk, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, overlap_inv]
      ring

private theorem central_mean (l : ℕ) (δ : ℝ) (u : Circle) :
    mode (l*l+l) (polar δ u) = (p l δ : ℂ) * mode (l*l+l) north := by
  have h := average_mode δ (l*l+l) (act 1 north)
  rw [average_frame, Nat.sqrt_add_eq l (by omega), act_one] at h
  simp only [act_one, central_polar l δ, integral_const, probReal_univ, one_smul] at h
  rw [central_polar l δ u]
  exact h

private theorem kernel_north (l : ℕ) (δ : ℝ) (u : Circle) :
    (∑ j ∈ Finset.range (2*l+1), conj (mode (l*l+j) north) * mode (l*l+j) (polar δ u)) =
      (2*l+1 : ℂ) * p l δ := by
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · rw [central_mean, ← central_sq]
    ring
  · intro j hj hne
    have hj' : j ≤ l+l := by rw [Finset.mem_range] at hj; omega
    rw [mode_index l j hj' north, raw_north]
    simp [hne]

/-- The zonal kernel for degree l, normalized using uniform probability
on the sphere. -/
theorem addition (l : ℕ) (x y : Point) :
    (∑ j ∈ Finset.range (2*l+1), conj (mode (l*l+j) x) * mode (l*l+j) y) =
      (2*l+1 : ℂ) * leg l ((1-⟪x.val,y.val⟫)/2) := by
  obtain ⟨δ,u,hy,hcos⟩ := angle_coords x y
  have hx : act (frame x)⁻¹ x = north := by
    conv_lhs => arg 2; rw [← swapFrame_left north x]
    rw [← act_mul, frame, inv_mul_cancel, act_one]
  rw [hcos, hy, kernel_move, hx, kernel_north, leg_cos]

end Pendulum.Spherical
