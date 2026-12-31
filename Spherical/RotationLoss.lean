module

public import Spherical.FieldRotation
public import Spherical.DifferenceEnergy

/-!
# Controlling a rotation by the free-step loss

For a rotation by θ around any axis the magnetic frequencies of degree
l have size at most l. Beyond the low-degree range use the fixed
Legendre gap and the isometry bound instead.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

theorem spin_product (g h : Frame) (v : Modes) : spin (g*h) v = spin h (spin g v) := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    rw [spin_apply,spin_apply,spin_apply]
    congr 1

theorem spin_stepLoss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (g : Frame) (v : Modes) : stepLoss β (spin g v) = stepLoss β v := by
  unfold stepLoss
  rw [Intertwines.free g ⟨hd,hu⟩,LinearIsometry.norm_map,LinearIsometry.norm_map]

private def magFactor (u : Circle) (i : ℕ) : ℂ :=
  (u:ℂ)^i.sqrt * conj (u:ℂ)^slot i

private theorem mag_unit (u : Circle) (i : ℕ) : ‖magFactor u i‖ = 1 := by
  simp [magFactor]

private theorem spin_turn_apply (u : Circle) (v : Modes) (i : ℕ) :
    spin (turnFrame u) v i = magFactor u i * v i := by
  have he : spin (turnFrame u) (basis i) = magFactor u i • basis i := by
    rw [← transformC_mode,spin_apply,← map_smul]
    congr 1
    ext x
    exact mode_turn u i x
  have ht := (spin (turnFrame u)).inner_map_map (basis i) v
  rw [he,inner_smul_left,basis_inner,basis_inner] at ht
  rw [← ht,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,mag_unit]
  norm_num

private theorem mag_small (θ : ℝ) (i : ℕ) :
    ‖magFactor (Circle.exp θ) i - 1‖ ≤ 3*(i.sqrt:ℝ)*|θ| := by
  let z := ((Circle.exp θ):ℂ)
  have hn : ‖z‖ = 1 := Circle.norm_coe _
  have h (k : ℕ) : ‖z^k-1‖ ≤ (k:ℝ)*|θ| := by
    rw [show z^k = (Circle.exp ((k:ℝ)*θ):ℂ) by
      rw [← nsmul_eq_mul,Circle.exp_nsmul,Circle.coe_pow]]
    change ‖Complex.exp (↑((k:ℝ)*θ)*Complex.I)-1‖ ≤ _
    rw [mul_comm _ Complex.I]
    simpa [abs_mul] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := (k:ℝ)*θ)
  have hc : ‖conj z ^ slot i - 1‖ ≤ (slot i:ℝ)*|θ| := by
    simpa only [map_pow,map_sub,map_one,RCLike.norm_conj] using
      (show ‖conj (z^slot i-1)‖ ≤ (slot i:ℝ)*|θ| by rw [RCLike.norm_conj]; exact h _)
  unfold magFactor
  change ‖z^i.sqrt * conj z^slot i - 1‖ ≤ _
  rw [show z^i.sqrt * conj z^slot i - 1 = z^i.sqrt * (conj z^slot i-1) + (z^i.sqrt-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,hn,one_pow,one_mul]
  have hs : (slot i:ℝ) ≤ 2*i.sqrt := by exact_mod_cast slot_bound i
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg θ), h i.sqrt]

private theorem mag_bound {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (θ : ℝ) (i : ℕ) :
    ‖magFactor (Circle.exp θ) i - 1‖^2 ≤
      1024*(1+θ^2/β^2)*(1-p i.sqrt β^2) := by
  have hp : 0 ≤ 1-p i.sqrt β^2 := by
    rw [sub_nonneg,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (p_abs_le_one _ _ hd hu)
  rcases le_or_gt ((i.sqrt:ℝ)*(i.sqrt+1:ℝ)*Real.sin (β/2)^2) 1 with h | h
  · have h₁ := low_gap _ β hd hu h
    refine (pow_le_pow_left₀ (norm_nonneg _) (mag_small θ i) 2).trans ?_
    rw [mul_pow, sq_abs]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg θ),
      mul_nonneg (sq_nonneg β) hp, mul_nonneg (sq_nonneg θ) hp]
  · have h₁ := p_high_gap _ β hd hu h
    have hv := norm_sub_le (magFactor (Circle.exp θ) i) 1
    rw [mag_unit,norm_one] at hv
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    nlinarith only [h₁, mul_nonneg (by positivity : 0 ≤ θ^2/β^2) hp]

private theorem spin_turn_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (θ : ℝ) (v : Modes) :
    ‖spin (turnFrame (Circle.exp θ)) v - v‖^2 ≤
      1024*(1+θ^2/β^2)*stepLoss β v^2 := by
  rw [stepLoss_sq]
  refine hasSum_le ?_ (parseval _) (((parseval _).sub (parseval _)).mul_left _)
  intro i
  change ‖spin (turnFrame (Circle.exp θ)) v i - v i‖^2 ≤
    _ * (‖v i‖^2 - ‖step β v i‖^2)
  rw [spin_turn_apply,← sub_one_mul,step_apply _ hd hu,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (mag_bound hd hu θ i) (sq_nonneg ‖v i‖)]

theorem spin_rotation_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (g : Frame) (θ : ℝ) (v : Modes) :
    ‖spin (g⁻¹*turnFrame (Circle.exp θ)*g) v - v‖^2 ≤
      1024*(1+θ^2/β^2)*stepLoss β v^2 := by
  have he := spin_turn_loss hd hu θ (spin g⁻¹ v)
  rw [spin_stepLoss hd hu] at he
  rw [spin_product,spin_product]
  simpa only [map_sub,spin_inverse] using
    (show ‖spin g (spin (turnFrame (Circle.exp θ)) (spin g⁻¹ v) - spin g⁻¹ v)‖^2 ≤ _
      from (by rw [LinearIsometry.norm_map]; exact he : _ ≤ 1024*(1+θ^2/β^2)*stepLoss β v^2))

end Pendulum.Spherical
