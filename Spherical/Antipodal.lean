module

public import Spherical.Midpoint
public import Spherical.PhaseFunction

/-!
# Change of variables for the slow direction

Replacing every odd vertex by its antipode turns the angle π−δ into δ.
For an even number of steps the final antipodal factor cancels. The
identity holds for arbitrary bounded measurable vertex weights.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame ContinuousLinearMap
open scoped ComplexConjugate

def antipode (x : Point) := act (-1) x

@[simp] theorem antipode_val (x : Point) : (antipode x).val = -x.val := rfl

@[simp] theorem antipode_twice (x : Point) : antipode (antipode x) = x :=
  Subtype.ext (by rw [antipode_val, antipode_val, neg_neg])

@[fun_prop] theorem antipode_continuous : Continuous antipode := act_right _

theorem integral_antipode (f : Point → ℂ) (hf : Measurable f) :
    (∫ x, f (antipode x) ∂uniform) = ∫ x, f x ∂uniform := by
  have hm : Measurable (fun x => f (antipode x)) := hf.comp antipode_continuous.measurable
  unfold uniform
  rw [integral_map (act_left north).aemeasurable hm.aestronglyMeasurable,
    integral_map (act_left north).aemeasurable hf.aestronglyMeasurable]
  have ha (g : Frame) : antipode (act g north) = act (g * (-1)) north := by
    apply Subtype.ext
    rw [antipode_val, act_mul]
    change -(g.val north.val) = g.val (-north.val)
    rw [map_neg]
  simp_rw [ha]
  exact integral_mul_right_eq_self (fun g => f (act g north)) (-1)

theorem mode_antipode (i : ℕ) (x : Point) :
    mode i (antipode x) = (-1:ℂ)^i.sqrt * mode i x := by
  have hz : height (antipode x) = -height x := rfl
  have hw : horizontal (antipode x) = -horizontal x := by
    simp [horizontal, add_comm]
  have hq : quad (height (antipode x)) (horizontal (antipode x)) =
      -quad (height x) (horizontal x) := by
    rw [hz, hw]
    simp only [quad, Complex.ofReal_neg, mul_neg, map_neg, neg_mul]
    ring
  rw [mode_apply, mode_apply, harmonic_eq, harmonic_eq, raw, raw, hq, ← neg_one_mul, mul_pow,
    ← map_one (Polynomial.C : ℂ →+* Polynomial ℂ), ← map_neg, ← map_pow,
    Polynomial.coeff_C_mul, mul_div_assoc]

def Weight.reflect (w : Weight) : Weight where
  val x := w (antipode x)
  measurable := w.measurable.comp antipode_continuous.measurable
  bounded := by
    obtain ⟨M, hM⟩ := w.bounded
    exact ⟨M, fun x => hM (antipode x)⟩

@[simp] theorem Weight.reflect_apply (w : Weight) (x : Point) : w.reflect x = w (antipode x) := rfl

private theorem matrix_entry (w : Weight) (i j : ℕ) :
    w.matrix (basis j) i = ∫ x, conj (mode i x) * (w x * mode j x) ∂uniform := by
  rw [← fourier_mode j, Weight.matrix_apply, fourier_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeC_ae (mode i), includeC_ae (mode j), w.multiplier_ae (includeC (mode j))]
    with x hi hj hw
  rw [hi, hw, hj, RCLike.inner_apply, mul_comm]

theorem parity_basis (i : ℕ) : parity (basis i) = (-1:ℂ)^i.sqrt • basis i := by
  apply lp.ext
  funext j
  change parity (basis i) j = (-1:ℂ)^i.sqrt * basis i j
  rw [parity_apply]
  by_cases h : j = i
  · rw [h]
  · rw [basis, lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

theorem Weight.reflect_matrix (w : Weight) : w.reflect.matrix = parity * w.matrix * parity := by
  apply matrix_ext
  intro j
  apply lp.ext
  funext i
  rw [mul_apply_eq_comp, parity_basis, map_smul, mul_apply_eq_comp]
  change w.reflect.matrix (basis j) i = (-1:ℂ)^j.sqrt * parity (w.matrix (basis j)) i
  rw [matrix_entry, parity_apply, matrix_entry, ← integral_antipode _ (by
    exact ((mode i).continuous.conj.measurable.mul
      (w.reflect.measurable.mul (mode j).continuous.measurable))),
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [mode_antipode, reflect_apply, antipode_twice, map_mul, map_pow, map_neg, map_one]
  ring

theorem parity_commute (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    parity * fullStep δ = fullStep δ * parity := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp only [mul_apply_eq_comp, parity_apply, fullStep_apply _ hd, mul_left_comm]

/-- Reflect exactly the vertices with odd index, starting at index zero. -/
def alternate : List Weight → List Weight
  | [] => []
  | [w] => [w]
  | w :: v :: L => w :: v.reflect :: alternate L

theorem matrixWord_slow (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) (L : List Weight)
    (he : Even L.length) :
    matrixWord (Real.pi-δ) (L.map Weight.matrix) =
      matrixWord δ ((alternate L).map Weight.matrix) := by
  induction L using alternate.induct with
  | case1 => rfl
  | case2 w => simp at he
  | case3 w v L ih =>
    have hL : Even L.length := by
      simp only [List.length_cons, Nat.even_iff] at he ⊢
      omega
    have hf : fullStep (Real.pi-δ) = parity * fullStep δ := by
      rw [parity_commute δ hd, fullStep_parity δ hd]
    simp only [alternate, List.map_cons, matrixWord, ih hL, Weight.reflect_matrix]
    nth_rw 2 [hf]
    rw [fullStep_parity δ hd]
    simp only [mul_assoc]

end Pendulum.Spherical
