module

public import Spherical.CommutatorLimit
public import Spherical.Strong

/-!
# Strong limits of the normalized phase commutators

The phase generator is multiplication by i b cos θ / 2. The normalized
second commutator tends strongly to −b² sin² θ / 8. Dividing by the
duration 2δ² of a pair gives the potential −b² sin² θ / 16 in the
generator. Fields are allowed to vary with the step size.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

def potential (b : ℝ) : Op := (-(b:ℂ)^2 / 16) • (1 - latitude^2)

theorem potential_commute (b : ℝ) : Commute (generator b) (potential b) :=
  (((Commute.one_right latitude).sub_right ((Commute.refl _).pow_right 2)).smul_right
    (-(b:ℂ)^2 / 16)).smul_left (scale b)

theorem bracket_scale_left (a : ℂ) (X Y : Op) :
    bracket (a • X) Y = a • bracket X Y := by
  rw [bracket, bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracket_scale_right (a : ℂ) (X Y : Op) :
    bracket X (a • Y) = a • bracket X Y := by
  rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem scale_sq (b : ℝ) :
    (scale b)^2 • ((1/2:ℂ) • (1-latitude^2 : Op)) = (2:ℝ) • potential b := by
  rw [potential, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  rw [scale, mul_pow, Complex.I_sq]
  push_cast
  ring

variable {δ b : ℕ → ℝ} {b₀ : ℝ} (hd : Tendsto δ atTop (𝓝 0))
  (hp : ∀ᶠ n in atTop, 0 < δ n) (hb : Tendsto b atTop (𝓝 b₀))

include hd hp in
private theorem normalized_strong {A : ℝ → Op} {B : Op} {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ d : ℝ, 0 < d → d ≤ Real.pi/4 → ‖A d‖ ≤ C * d^k)
    (hh : ∀ i, Tendsto (fun d : ℝ => (((d^k)⁻¹ : ℝ) : ℂ) • (A d (basis i)))
      (𝓝[>] 0) (𝓝 (B (basis i)))) :
    Strong (fun n => (((δ n)^k)⁻¹ : ℝ) • A (δ n)) B := by
  apply Strong.of_basis hc
  · filter_upwards [hp, hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n hn hu
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < δ n ^ k)).mpr
      ((h _ hn hu).trans_eq (mul_comm _ _))
  · intro i
    have hh' := (hh i).comp (tendsto_nhdsWithin_iff.mpr ⟨hd, hp⟩)
    simp only [Complex.coe_smul] at hh'
    exact hh'

include hb in
private theorem scale_tendsto : Tendsto (fun n => scale (b n)) atTop (𝓝 (scale b₀)) :=
  (hb.ofReal.div_const 2).mul_const Complex.I

include hd hp hb

theorem first_strong :
    Strong (fun n => ((δ n)⁻¹ : ℝ) • bracket (generator (b n)) (step (δ n))) 0 := by
  have h := normalized_strong hd hp (A := fun d => bracket latitude (step d)) (B := 0)
    (k := 1) (C := 4) (by norm_num) (by simpa [bracket] using latitude_first)
    (by simpa [bracket] using latitude_first_limit)
  have hs := h.smul (scale_tendsto hb)
  simp only [generator, bracket_scale_left, smul_comm _ (scale _), pow_one, smul_zero] at hs ⊢
  exact hs

theorem mixed_strong :
    Strong (fun n => (((δ n)^2)⁻¹ : ℝ) •
      bracket (bracket (generator (b n)) (step (δ n))) (step (δ n))) 0 := by
  have h := normalized_strong hd hp
    (A := fun d => bracket (bracket latitude (step d)) (step d)) (B := 0)
    (k := 2) (C := 8) (by norm_num) latitude_mixed latitude_mixed_limit
  have hs := h.smul (scale_tendsto hb)
  simp only [generator, bracket_scale_left, smul_comm _ (scale _), smul_zero] at hs ⊢
  exact hs

theorem second_strong :
    Strong (fun n => (((δ n)^2)⁻¹ : ℝ) •
      bracket (generator (b n)) (bracket (generator (b n)) (step (δ n))))
      ((2:ℝ) • potential b₀) := by
  have h := normalized_strong hd hp
    (A := fun d => bracket latitude (bracket latitude (step d))) (B := (1/2:ℂ) • (1-latitude^2))
    (k := 2) (C := 32) (by norm_num) latitude_second latitude_second_limit
  have hs := h.smul ((scale_tendsto hb).pow 2)
  rw [scale_sq] at hs
  simp only [generator, bracket_scale_left, bracket_scale_right, smul_smul, ← sq,
    smul_comm _ ((scale _)^2)]
  exact hs

end Pendulum.Spherical
