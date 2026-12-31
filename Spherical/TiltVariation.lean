module

public import Spherical.FieldRotation

/-!
# A moving polar component of a tilted field

The second commutator is quadratic in the generator. Interpolation at
three fixed fields transfers the fixed-direction estimates to moving
fields without selecting a continuous polar frame at the zero vector.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem tiltGenerator_skew (e : Point) (a z : ℝ) : tiltGenerator e a z ∈ skewAdjoint Op := by
  refine (skewAdjoint Op).add_mem (gen_skew a)
    (IsSelfAdjoint.smul_mem_skewAdjoint ?_ ?_)
  · simp [skewAdjoint.mem_iff,scale]
  · rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint,coordOp_adjoint]

theorem tiltPhase_norm (e : Point) (a z : ℝ) : ‖tiltPhase e a z‖ = 1 := by
  simpa [tiltPhase] using unit_exp (tiltGenerator_skew e a z) 1

theorem tiltPhase_inv (e : Point) (a z : ℝ) : tiltPhase e a z * tiltPhase e (-a) (-z) = 1 := by
  simp only [tiltPhase,tiltGenerator_neg]
  simpa using exp_cancel (tiltGenerator e a z) 1

theorem tiltPair_norm (e : Point) (d a z : ℝ) : ‖tiltPair e d a z‖ ≤ 1 := by
  have hf (b c : ℝ) : ‖tiltForward e d b c‖ ≤ 1 := by
    rw [tiltForward]
    refine (norm_mul_le _ _).trans ?_
    rw [tiltPhase_norm,mul_one]
    exact (norm_mul_le _ _).trans (by rw [tiltPhase_norm,one_mul]; exact step_norm d)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hf _ _)).trans (hf _ _))

private theorem tilt_commute (e : Point) (a z : ℝ) :
    Commute (tiltGenerator e a z) (tiltPotential e a z) := by
  have h : Commute latitude (coordOp e) := by
    rw [← latitude_matrix]
    exact      (show vertexOp Zfun * vertexOp (coordFun e) = vertexOp (coordFun e) * vertexOp Zfun from
        by rw [← vertexOp_mul,← vertexOp_mul,mul_comm])
  have h' : Commute (tiltGenerator e a z) (a • latitude + z • coordOp e) := by
    unfold tiltGenerator generator
    exact ((((Commute.refl latitude).smul_right a).add_right (h.smul_right z)).smul_left _).add_left
      (((h.symm.smul_right a).add_right ((Commute.refl _).smul_right z)).smul_left _)
  exact (((Commute.one_right _).smul_right _).sub_right (h'.pow_right 2)).smul_right _

private theorem tilt_step (e : Point) (a b z : ℝ) :
    tiltGenerator e (a+b) z = tiltGenerator e a z + (b:ℂ) • generator 1 := by
  simp only [tiltGenerator,generator,scale,Complex.ofReal_add,Complex.ofReal_one,smul_smul,
    add_div,add_mul,add_smul]
  rw [show (b:ℂ) * (1/2 * Complex.I) = (b:ℂ)/2 * Complex.I by ring,add_right_comm]

private theorem quad_step (Y Z T : Op) (b : ℂ) :
    bracket (Y+b • Z) (bracket (Y+b • Z) T) = bracket Y (bracket Y T) +
      b • (bracket (Y+Z) (bracket (Y+Z) T) + -bracket Y (bracket Y T)) +
      (b^2-b) • bracket Z (bracket Z T) := by
  simp only [bracket,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,
    smul_sub,smul_smul,pow_two,sub_smul]
  module

private theorem linear_step (Y Z T : Op) (b : ℂ) :
    bracket (Y+b • Z) T = bracket Y T + b • bracket Z T := by
  rw [bracket,bracket,bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

variable {δ a : ℕ → ℝ} {a₀ : ℝ}

theorem tiltGenerator_limit (e : Point) (z : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n => tiltGenerator e (a n) z) atTop (𝓝 (tiltGenerator e a₀ z)) :=
  (((ha.ofReal.div_const 2).mul_const Complex.I).smul_const latitude).add_const _

local instance : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op

theorem tiltPhase_limit (e : Point) (z : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n => tiltPhase e (a n) z) atTop (𝓝 (tiltPhase e a₀ z)) :=
  NormedSpace.exp_continuous.continuousAt.tendsto.comp (tiltGenerator_limit e z ha)

theorem tilt_quotient_limit (e : Point) (z : ℝ) (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (ha : Tendsto a atTop (𝓝 a₀)) :
    Strong (fun n => (2*(δ n)^2)⁻¹ • (tiltPair e (δ n) (a n) z - step (δ n)^2))
      (tiltPotential e a₀ z) := by
  let c := fun n => ((a n-a₀:ℝ):ℂ)
  have hc : Tendsto c atTop (𝓝 0) := by simpa [c] using (ha.sub_const a₀).ofReal
  have hq : Tendsto (fun n => (c n)^2 - c n) atTop (𝓝 0) := by
    simpa using (hc.pow 2).sub hc
  let Y := tiltGenerator e a₀ z
  let Z := generator 1
  have hy (n : ℕ) : tiltGenerator e (a n) z = Y + c n • Z := by
    simpa only [add_sub_cancel] using tilt_step e a₀ (a n-a₀) z
  have hy' : tiltGenerator e (a₀+1) z = Y+Z := by rw [tilt_step,Complex.ofReal_one,one_smul]
  obtain ⟨h₁,h₂,h₃⟩ := tilt_fixed_strong hd hp e a₀ z
  have h₄ := (tilt_fixed_strong hd hp e (a₀+1) z).2.2
  rw [hy'] at h₄
  have hu := h₁.add ((first_strong hd hp (tendsto_const_nhds (x := 1))).smul hc)
  have hv := h₂.add ((mixed_strong hd hp (tendsto_const_nhds (x := 1))).smul hc)
  have hw := (h₃.add ((h₄.add h₃.neg).smul hc)).add
    ((second_strong hd hp (tendsto_const_nhds (x := 1))).smul hq)
  simp only [zero_smul,add_zero] at hu hv hw
  have ht : Strong (fun n => step (δ n)) 1 :=
    ⟨⟨1,(step_mark δ hd).bound⟩,(step_mark δ hd).strong⟩
  have h : Strong (fun n => (2*(δ n)^2)⁻¹ •
      (path (tiltGenerator e (a n) z) (step (δ n)) 1 - step (δ n)^2))
      ((1/2:ℝ) • (2:ℝ) • tiltPotential e a₀ z) := by
    refine defect_strong (tiltGenerator_limit e z ha) (fun n => tiltGenerator_skew _ _ _)
      ht (fun n => step_norm _) ?_ ?_ ?_ ((tilt_commute _ _ _).smul_right _)
    · simp only [hy, linear_step, smul_add,smul_comm _ (c _)]
      exact hu
    · simp only [hy, quad_step, smul_add, smul_neg, smul_comm _ (c _),
        smul_comm _ ((c _)^2 - c _)]
      simp only [smul_add,smul_neg] at hw
      exact hw
    · simp only [hy, linear_step, smul_add,smul_comm _ (c _)]
      exact hv
  rw [smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] at h
  simpa only [path,rotate,one_smul,neg_neg,tiltPair,tiltForward,tiltPhase,tiltGenerator_neg] using h

end Pendulum.Spherical
