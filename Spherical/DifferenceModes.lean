module

public import Spherical.DifferencePhase
public import Spherical.Axis

/-!
# The difference generator on rotated spherical harmonics

Choose the polar axis along the increment component e. Its coordinate
multiplier then has the usual two neighbouring degrees. The eigenvalue
of Δ/4 on degree l is −l(l+1)/4, so the difference of the two step
multipliers divided by δ² converges to the difference of the corresponding
eigenvalues. This identifies [Δ/4, Mₑ] on a dense family of test vectors.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-- Use e as the polar direction before taking spherical coefficients. -/
def axialTransform (e : Point) : C(Point,ℂ) →L[ℂ] Modes :=
  transformC.comp (ContinuousMap.compCLM ℂ ℂ ⟨act (frame e),act_right _⟩)

def axialMode (e : Point) (i : ℕ) : Modes := axialTransform e (mode i)

theorem axialTransform_dense (e : Point) : DenseRange (axialTransform e) := by
  let R := ContinuousMap.compCLM ℂ ℂ (⟨act (frame e),act_right _⟩ : C(Point,Point))
  have hr : Function.Surjective R := by
    intro f
    refine ⟨⟨fun x => f (act (frame e)⁻¹ x), f.continuous.comp (act_right _)⟩, ?_⟩
    ext x : 1
    change f (act (frame e)⁻¹ (act (frame e) x)) = _
    rw [← act_mul, inv_mul_cancel, act_one]
  exact transformC_dense.comp hr.denseRange transformC.continuous

theorem axialMode_step {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) (i : ℕ) :
    step δ (axialMode e i) = (p i.sqrt δ : ℂ) • axialMode e i := by
  let f : C(Point,ℂ) := ⟨fun x => mode i (act (frame e) x), (mode i).continuous.comp (act_right _)⟩
  change step δ (transformC f) = _ • transformC f
  rw [← transformC_step hd hu, ← map_smul]
  congr 1
  ext x : 1
  change (∫ u, mode i (act (frame e) (neighbor x δ u)) ∂TangentFrame.direction) =
    (p i.sqrt δ : ℂ) * mode i (act (frame e) x)
  rw [← average_act, average_mode]

theorem axialMode_coord (e : Point) (i : ℕ) :
    coordOp e (axialMode e i) = axialTransform e (Zfun * mode i) := by
  let f : C(Point,ℂ) := ⟨fun x => mode i (act (frame e) x), (mode i).continuous.comp (act_right _)⟩
  change coordOp e (transformC f) = transformC _
  rw [← transformC_coord]
  congr 1
  ext x : 1
  change (↑(inner ℝ e.val x.val) : ℂ) * mode i (act (frame e) x) =
    (↑(height (act (frame e) x)) : ℂ) * mode i (act (frame e) x)
  rw [height_frame]

def coordUp (e : Point) (i : ℕ) : Modes := (coeff i : ℂ) • axialMode e (up i)

def coordDown (e : Point) (i : ℕ) : Modes := coordOp e (axialMode e i) - coordUp e i

theorem coordUp_step {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) (i : ℕ) :
    step δ (coordUp e i) = (p (i.sqrt+1) δ : ℂ) • coordUp e i := by
  rw [coordUp, map_smul, axialMode_step hd hu, up_sqrt, smul_comm]

theorem coordDown_step {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) (i : ℕ) :
    step δ (coordDown e i) = (p (i.sqrt-1) δ : ℂ) • coordDown e i := by
  rw [coordDown, axialMode_coord]
  by_cases h : ∃ k, up k = i
  · obtain ⟨k,rfl⟩ := h
    rw [mode_height_up, map_add, map_smul, map_smul]
    change step δ (coordUp e (up k) + (coeff k : ℂ) • axialMode e k - coordUp e (up k)) =
      _ • (coordUp e (up k) + (coeff k : ℂ) • axialMode e k - coordUp e (up k))
    rw [add_sub_cancel_left, map_smul, axialMode_step hd hu, up_sqrt, Nat.add_sub_cancel, smul_comm]
  · rw [mode_height_edge i h, map_smul]
    change step δ (coordUp e i - coordUp e i) = _ • (coordUp e i - coordUp e i)
    rw [sub_self, map_zero, smul_zero]

/-- The eigenvalue of the spherical Laplacian divided by four. -/
def modeRate (l : ℕ) : ℝ := -(l:ℝ) * (l+1) / 4

/-- [Δ/4, Mₑ] on the i-th harmonic with polar axis e. -/
def differenceGenerator (e : Point) (i : ℕ) : Modes :=
  (modeRate (i.sqrt+1) - modeRate i.sqrt) • coordUp e i +
  (modeRate (i.sqrt-1) - modeRate i.sqrt) • coordDown e i

private theorem modeRate_limit (l : ℕ) :
    Tendsto (fun δ => (p l δ - 1) / δ^2) (𝓝[>] (0:ℝ)) (𝓝 (modeRate l)) := by
  have hp : Tendsto (p l) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (p_tendsto l)
  have h₂ := (p_generator l).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hh := (h₂.const_mul 2).div (hp.add_const 1) (by norm_num)
  rw [show 2 * (-(l * ((l:ℝ)+1)) / 4) / (1 + 1) = modeRate l by unfold modeRate; ring] at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually_const_le (by norm_num : (0:ℝ) < 1),
    self_mem_nhdsWithin] with δ hx hδ
  change 0 < δ at hδ
  have hn : 0 < p l δ + 1 := by linarith
  simp only [Pi.div_apply]
  field_simp
  ring

theorem scaledDifference_mode_limit (e : Point) (i : ℕ) :
    Tendsto (fun δ => scaledDifference δ e (axialMode e i)) (𝓝[>] (0:ℝ))
      (𝓝 (differenceGenerator e i)) := by
  have ht := modeRate_limit i.sqrt
  have h := (((modeRate_limit (i.sqrt+1)).sub ht).smul_const (coordUp e i)).add
    (((modeRate_limit (i.sqrt-1)).sub ht).smul_const (coordDown e i))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const
      (by positivity : 0 < Real.pi/4)] with δ hd hu
  have he : coordOp e (axialMode e i) = coordUp e i + coordDown e i :=
    (add_sub_cancel _ _).symm
  simp only [scaledDifference,difference,smul_apply,sub_apply,mul_apply_eq_comp,
    axialMode_step hd hu,map_smul_of_tower,he,map_add,coordUp_step hd hu,coordDown_step hd hu,
    Complex.coe_smul]
  simp only [div_eq_mul_inv]
  module

theorem coordOp_adjoint (e : Point) : adjoint (coordOp e) = coordOp e := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left]
  induction x using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    induction y using transformC_dense.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih g =>
      rw [← transformC_coord, ← transformC_coord]
      change ⟪fourier (includeC f),fourier (includeC (coordFun e * g))⟫_ℂ =
        ⟪fourier (includeC (coordFun e * f)),fourier (includeC g)⟫_ℂ
      rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
        includeC_inner,includeC_inner]
      apply integral_congr_ae
      filter_upwards with z
      simp only [mul_apply,map_mul,coordFun,ContinuousMap.coe_mk,Complex.conj_ofReal]
      ring

theorem scaledDifference_skew {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) :
    adjoint (scaledDifference δ e) = -scaledDifference δ e := by
  have hm (A B : Op) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp _ _
  rw [scaledDifference,difference, ← Complex.coe_smul,map_smulₛₗ,map_sub,hm,hm,coordOp_adjoint,
    step_adjoint δ hd hu, ← neg_sub (step δ * coordOp e), smul_neg]
  simp

end Pendulum.Spherical
