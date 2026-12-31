module

public import Spherical.Function

/-!
# Unit norms of the spherical modes

Multiplication by the real height is symmetric. Its Jacobi relation
therefore propagates the squared norm unchanged along a fixed magnetic
index. At the two ends of each degree the squared absolute value of the
unnormalized mode is a power of the squared horizontal radius. The unit
sphere identity gives the recurrence for these moments.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped ComplexConjugate

private def modeSq (i : ℕ) : ℂ := ∫ x, conj (mode i x) * mode i x ∂uniform

private theorem product_int (i j : ℕ) :
    Integrable (fun x => conj (mode i x) * mode j x) uniform :=
  ((mode i).continuous.conj.mul (mode j).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem cross_term (i j k : ℕ) (a b : ℂ) (f : Point → ℂ)
    (hz : (∫ x, conj (mode i x) * mode j x ∂uniform) = 0)
    (hf : ∀ x, f x = a * (conj (mode i x) * mode j x) + b * (conj (mode k x) * mode k x)) :
    (∫ x, f x ∂uniform) = b * modeSq k := by
  simp_rw [hf]
  rw [integral_add ((product_int i j).const_mul _) ((product_int k k).const_mul _),
    integral_const_mul, integral_const_mul, hz, mul_zero, zero_add, modeSq]

private theorem modeSq_up
    (ho : ∀ i j : ℕ, i ≠ j → (∫ x, conj (mode i x) * mode j x ∂uniform) = 0) (i : ℕ) :
    modeSq (up i) = modeSq i := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (coeff_pos i).ne')
  calc
    _ = ∫ x, conj (mode (up i) x) * (height x * mode i x) ∂uniform := by
      symm
      by_cases h : ∃ k, up k = i
      · obtain ⟨k, rfl⟩ := h
        apply cross_term (up (up k)) k _ (coeff k) _ _
          (ho _ _ (by unfold up; omega))
        intro x
        have e : (height x:ℂ) * mode (up k) x =
            (coeff (up k):ℂ) * mode (up (up k)) x + (coeff k:ℂ) * mode k x :=
          harmonic_height_up k _ _ (point_eq x)
        rw [e]
        ring
      · have he (x : Point) : (height x:ℂ) * mode i x = (coeff i:ℂ) * mode (up i) x :=
          harmonic_height_edge i h _ _ (point_eq x)
        simp_rw [he, mul_left_comm (conj _) (coeff i : ℂ)]
        rw [integral_const_mul, modeSq]
    _ = _ := by
      apply cross_term (up (up i)) i _ (coeff (up i)) _ _ (ho _ _ (by unfold up; omega))
      intro x
      have e : (height x:ℂ) * mode (up i) x =
          (coeff (up i):ℂ) * mode (up (up i)) x + (coeff i:ℂ) * mode i x :=
        harmonic_height_up i _ _ (point_eq x)
      have he := congrArg (conj : ℂ → ℂ) e
      simp only [map_add, map_mul, Complex.conj_ofReal] at he
      rw [← mul_assoc, mul_comm _ (height x : ℂ), he]
      ring

private def moment (l : ℕ) : ℂ :=
  ∫ x, (horizontal x * conj (horizontal x)) ^ l ∂uniform

private theorem edge_sq (i : ℕ) (h : ¬ ∃ k, up k = i) (x : Point) :
    (horizontal x * conj (horizontal x)) ^ i.sqrt =
      (rawNorm i.sqrt 0:ℂ)^2 * (conj (mode i x) * mode i x) := by
  have hr : raw i.sqrt (slot i) (height x) (horizontal x) =
      (rawNorm i.sqrt (slot i) : ℂ) * mode i x :=
    raw_harmonic i _ _
  have hn : rawNorm i.sqrt 0 = rawNorm i.sqrt (slot i) := by
    rcases slot_edge i h with ht | ht
    · rw [ht]
    · simp [ht, rawNorm]
  rw [hn, sq, mul_mul_mul_comm, ← hr]
  rw [← Complex.conj_ofReal (rawNorm _ _), ← map_mul, ← hr]
  rcases slot_edge i h with ht | ht
  · rw [ht, raw_bottom, map_pow, ← mul_pow, mul_comm]
  · simp [ht, raw_top, ← mul_pow]

private theorem edge_moment (i : ℕ) (h : ¬ ∃ k, up k = i) :
    moment i.sqrt = (rawNorm i.sqrt 0:ℂ)^2 * modeSq i := by
  unfold moment
  simp_rw [edge_sq i h]
  rw [integral_const_mul, modeSq]

private theorem bottom_edge (l : ℕ) : ¬ ∃ k, up k = l*l := by
  rintro ⟨k, hk⟩
  have h : slot (l*l) = 0 := by simp [slot, Nat.sqrt_eq]
  rw [← hk, slot_up] at h
  omega

private theorem bottom_norm (l : ℕ) :
    rawNorm (l+1) 0 ^ 2 = (1 - coeff (l*l)^2) * rawNorm l 0 ^ 2 := by
  rw [coeff_sq, edge _ (bottom_edge l), Nat.sqrt_eq, rawNorm_sq, rawNorm_sq,
    Nat.sub_zero, Nat.sub_zero, show 2*(l+1) = 2*l+1+1 by ring,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem moment_eq
    (ho : ∀ i j : ℕ, i ≠ j → (∫ x, conj (mode i x) * mode j x ∂uniform) = 0) (l : ℕ) :
    moment l = (rawNorm l 0 : ℂ) ^ 2 := by
  induction l with
  | zero => simp [moment, rawNorm, integral_const]
  | succ l ih =>
    have hi := edge_moment _ (bottom_edge l)
    rw [Nat.sqrt_eq] at hi
    have hr (x : Point) : (horizontal x * conj (horizontal x)) ^ (l + 1) =
        (horizontal x * conj (horizontal x)) ^ l -
        ((coeff (l*l):ℂ)^2 * (rawNorm l 0:ℂ)^2) *
          (conj (mode (up (l*l)) x) * mode (up (l*l)) x) := by
      have hz : (height x:ℂ) * mode (l*l) x = (coeff (l*l):ℂ) * mode (up (l*l)) x :=
        harmonic_height_edge _ (bottom_edge l) _ _ (point_eq x)
      have hs := edge_sq _ (bottom_edge l) x
      rw [Nat.sqrt_eq] at hs
      rw [pow_succ, hs, show horizontal x * conj (horizontal x) = 1 - (height x:ℂ)^2 from
        eq_sub_of_add_eq' (point_eq x)]
      have hz' := congrArg (conj : ℂ → ℂ) hz
      simp only [map_mul, Complex.conj_ofReal] at hz'
      linear_combination
        -(rawNorm l 0:ℂ)^2 * (height x:ℂ) * conj (mode (l*l) x) * hz -
        (rawNorm l 0:ℂ)^2 * (coeff (l*l):ℂ) * mode (up (l*l)) x * hz'
    have hint : Integrable (fun x => (horizontal x * conj (horizontal x)) ^ l) uniform :=
      ((horizontal_continuous.mul horizontal_continuous.conj).pow _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hn : (rawNorm (l+1) 0:ℂ)^2 = (1 - (coeff (l*l):ℂ)^2) * (rawNorm l 0:ℂ)^2 := by
      exact_mod_cast bottom_norm l
    unfold moment
    simp_rw [hr]
    rw [integral_sub hint ((product_int _ _).const_mul _), integral_const_mul, hn]
    change moment l - _ * modeSq (up (l*l)) = _
    rw [modeSq_up ho, mul_assoc, ← hi, ih]
    ring

/-- The generating polynomial normalization gives unit L² norm as soon as
the distinct modes are orthogonal. -/
theorem mode_unit
    (ho : ∀ i j : ℕ, i ≠ j → (∫ x, conj (mode i x) * mode j x ∂uniform) = 0) (i : ℕ) :
    (∫ x, conj (mode i x) * mode i x ∂uniform) = 1 := by
  change modeSq i = 1
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : ∃ k, up k = i
    · obtain ⟨k, rfl⟩ := h
      exact (modeSq_up ho k).trans (ih k (by unfold up; omega))
    · apply mul_left_cancel₀ (pow_ne_zero 2
        (Complex.ofReal_ne_zero.mpr (rawNorm_pos i.sqrt 0).ne'))
      rw [← edge_moment i h, moment_eq ho, mul_one]

end Pendulum.Spherical
