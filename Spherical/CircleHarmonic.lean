module

public import Spherical.CircleMean
public import Spherical.Geo
public import Spherical.HarmonicPoly
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Spherical averages of the generating polynomial

Evaluation of the quadratic generating polynomial at any complex argument
is a null linear form in the Cartesian coordinates. Its powers have a
known circle mean, so equality of polynomials identifies the mean of each
coefficient.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame Polynomial
open scoped RealInnerProductSpace ComplexConjugate

private theorem frame_rows (g : Frame) (i j : Fin 3) :
    ∑ k : Fin 3, (g.val (axis k) i : ℂ) * (g.val (axis k) j : ℂ) =
      if i = j then 1 else 0 := by
  have coord (k i : Fin 3) : g.val (axis k) i = (g⁻¹).val (axis i) k := by
    have h := Unitary.inner_map_map g ((g⁻¹).val (axis i)) (axis k)
    have hcancel : g.val ((g⁻¹).val (axis i)) = axis i := by
      change (g * g⁻¹).val (axis i) = _
      rw [mul_inv_cancel]
      rfl
    rw [hcancel, axis_inner, real_inner_comm, axis_inner] at h
    exact h
  have h := Unitary.inner_map_map g⁻¹ (axis i) (axis j)
  rw [axis_inner, PiLp.inner_apply] at h
  simp only [Real.inner_apply, axis, EuclideanSpace.single, PiLp.single_apply] at h
  simp only [coord]
  simpa only [axis, EuclideanSpace.single, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] using congrArg Complex.ofReal h

private def form (a : Fin 3 → ℂ) (v : Space) : ℂ := ∑ i, a i * (v i : ℂ)

private theorem form_sq (a : Fin 3 → ℂ) (g : Frame) :
    ∑ k : Fin 3, form a (g.val (axis k)) ^ 2 = ∑ i, a i ^ 2 := by
  simp only [form, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have h (j k : Fin 3) :
      a j * (g.val (axis k) j : ℂ) * (a i * (g.val (axis k) i : ℂ)) =
        a i * a j * ((g.val (axis k) i : ℂ) * (g.val (axis k) j : ℂ)) := by ring
  simp_rw [h, ← Finset.mul_sum, frame_rows]
  simp

private def coeffs (r : ℂ) : Fin 3 → ℂ := ![2*r, 1-r^2, Complex.I * (1+r^2)]

private theorem eval_form (r : ℂ) (x : Point) :
    eval r (quad (height x) (horizontal x)) = form (coeffs r) x.val := by
  simp [quad, height, horizontal, form, coeffs, Fin.sum_univ_three]
  ring

private theorem coeffs_null (r : ℂ) (x : Point) :
    form (coeffs r) x.val ^ 2 + form (coeffs r) ((frame x).val (axis 1)) ^ 2 +
      form (coeffs r) ((frame x).val (axis 2)) ^ 2 = 0 := by
  have h := form_sq (coeffs r) (frame x)
  have hn : (frame x).val (axis 0) = x.val := frame_north x
  rw [Fin.sum_univ_three, hn, Fin.sum_univ_three] at h
  rw [h]
  simp [coeffs, mul_pow, Complex.I_sq]
  ring

private theorem form_add (a : Fin 3 → ℂ) (v w : Space) :
    form a (v + w) = form a v + form a w := by
  simp [form, mul_add, Finset.sum_add_distrib]

private theorem form_smul (a : Fin 3 → ℂ) (t : ℝ) (v : Space) :
    form a (t • v) = t * form a v := by
  simp [form, Finset.mul_sum, mul_left_comm]

private theorem form_neighbor (r : ℂ) (x : Point) (δ : ℝ) (u : Circle) :
    form (coeffs r) (neighbor x δ u).val =
      Real.cos δ * form (coeffs r) x.val + Real.sin δ *
        (form (coeffs r) ((frame x).val (axis 1)) * (u : ℂ).re +
         form (coeffs r) ((frame x).val (axis 2)) * (u : ℂ).im) := by
  rw [neighbor_val, form_add, form_smul, form_smul, tangent, map_add, map_smul, map_smul,
    form_add, form_smul, form_smul]
  ring

private theorem raw_sum (l n : ℕ) (hn : 2*l < n) (z w r : ℂ) :
    ∑ j ∈ Finset.range n, raw l j z w * r ^ j = (eval r (quad z w)) ^ l := by
  rw [← eval_pow, eval_eq_sum_range' ((quad_power_degree l z w).trans_lt hn)]
  rfl

private theorem integrated_coeff (l j : ℕ) (z w : Circle → ℂ)
    (hz : Continuous z) (hw : Continuous w) (a b c : ℂ)
    (he : ∀ r : ℂ, (∫ u, eval r (quad (z u) (w u)) ^ l ∂direction) =
      c * eval r (quad a b) ^ l) :
    (∫ u, raw l j (z u) (w u) ∂direction) = c * raw l j a b := by
  let n := max j (2*l) + 1
  have hn : 2*l < n := Nat.lt_succ_of_le (le_max_right ..)
  have hj : j < n := Nat.lt_succ_of_le (le_max_left ..)
  let f (i : ℕ) (u : Circle) := raw l i (z u) (w u)
  have hf (i : ℕ) : Continuous (f i) := by
    have h := (raw_continuous l i).comp (hz.prodMk hw)
    exact h
  have hpoly : ∑ i ∈ Finset.range n, C (∫ u, f i u ∂direction) * X ^ i =
      C c * (quad a b) ^ l := by
    apply Polynomial.funext
    intro r
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← integral_mul_const]
    rw [← integral_finsetSum (Finset.range n) (f := fun i u => f i u * r ^ i)
      (fun i _ => ((hf i).mul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    simp only [f, raw_sum l n hn]
    exact he r
  have h := congrArg (fun q : ℂ[X] => q.coeff j) hpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at h
  simpa [hj, coeff_C_mul, f, raw] using h

/-- Averaging each raw spherical harmonic at angular step δ multiplies it
by Pₗ(cos δ), for every center x and every choice of the angle. -/
theorem raw_average (l j : ℕ) (δ : ℝ) (x : Point) :
    (∫ u : Circle, raw l j (height (neighbor x δ u)) (horizontal (neighbor x δ u))
      ∂TangentFrame.direction) = (p l δ : ℂ) * raw l j (height x) (horizontal x) := by
  apply integrated_coeff l j (fun u => height (neighbor x δ u))
    (fun u => horizontal (neighbor x δ u))
    ((height_continuous.comp (neighbor_continuous x δ)).ofReal)
    (horizontal_continuous.comp (neighbor_continuous x δ))
  intro r
  simp only [eval_form, form_neighbor]
  exact circle_null_mean δ _ _ _ (coeffs_null r x) l

end Pendulum.Spherical
