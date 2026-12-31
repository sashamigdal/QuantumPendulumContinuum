module

public import Spherical.ShortArc

/-!
# The open sum of physical vertices

On an arc at angle β close to π, the physical vertices already
alternate. Complete the partial sum t with the current unit vector x
to form (1−cos β)t+x. One step changes this vector by a centred
increment with second moment sin² β. This yields a uniform bound for
the free second moment and for a sum inside a phased operator word.
For two insertions the square of this potential, with the time
argument tripled, also bounds the fourth moment.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame Finset
open scoped RealInnerProductSpace

def arcMomentBound (β : ℝ) (m : ℕ) (t : Space) (x : Point) : ℝ :=
  2 * ‖(1-Real.cos β) • t + x.val‖^2 + 2 * (1 + m * Real.sin β ^ 2)

private theorem moment_step (β : ℝ) (x : Point) (v : Space) :
    (∫ u, ‖v + (neighbor x β u).val‖^2 ∂direction) =
      ‖v + Real.cos β • x.val‖^2 + Real.sin β ^ 2 := by
  simp_rw [add_comm v,norm_add_sq_real,point_norm]
  rw [integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (integrable_const _),integral_const,probReal_univ,one_smul,integral_add (integrable_const _) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (.of_compactSpace _)),integral_const,probReal_univ,one_smul,
    integral_const_mul,average_dot_vector,norm_smul,point_norm,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_smul_left]
  linarith [Real.sin_sq_add_cos_sq β]

theorem arcMomentBound_succ (β : ℝ) (n : ℕ) (t : Space) (x : Point) :
    (∫ u, arcMomentBound β n (t+x.val) (neighbor x β u) ∂direction) =
      arcMomentBound β (n+1) t x := by
  unfold arcMomentBound
  rw [integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (integrable_const _),integral_const,probReal_univ,one_smul,integral_const_mul,moment_step]
  rw [smul_add,add_assoc,← add_smul,sub_add_cancel,one_smul,Nat.cast_succ]
  ring

theorem arcMomentBound_zero {β : ℝ} (hc : Real.cos β ≤ 0) (t : Space) (x : Point) :
    ‖t‖^2 ≤ arcMomentBound β 0 t x := by
  let v := (1-Real.cos β) • t + x.val
  have ht : ‖t‖ ≤ ‖v‖ + 1 := by
    have h := norm_sub_le v x.val
    rw [show v-x.val = (1-Real.cos β) • t by exact add_sub_cancel_right _ _,
      point_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at h
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) h
  have h := pow_le_pow_left₀ (norm_nonneg _) ht 2
  change ‖t‖^2 ≤ 2*‖v‖^2 + 2*(1+(↑(0:ℕ))*Real.sin β ^2)
  push_cast
  nlinarith [sq_nonneg (‖v‖-1)]

theorem arcMomentBound_empty (β : ℝ) (m : ℕ) (x : Point) :
    arcMomentBound β m 0 x = 4 + 2 * m * Real.sin β ^ 2 := by
  rw [arcMomentBound,smul_zero,zero_add,point_norm]
  ring

private theorem free_arc_moment {β : ℝ} (hc : Real.cos β ≤ 0) (n : ℕ) (x : Point) (t : Space) :
    ‖pathIntegral β n x (fun X => (↑(‖t + ∑ i ∈ range n, (X i).val‖^2):ℂ))‖ ≤
      arcMomentBound β n t x := by
  induction n generalizing x t with
  | zero =>
    simpa [pathIntegral] using arcMomentBound_zero hc t x
  | succ n ih =>
    rw [pathIntegral,← arcMomentBound_succ]
    apply norm_integral_le_of_norm_le (Continuous.integrable_of_hasCompactSupport
      (by unfold arcMomentBound; fun_prop) (.of_compactSpace _))
    refine .of_forall fun u => ?_
    simp_rw [sum_range_succ',pathCons,add_comm _ x.val,← add_assoc]
    rw [add_comm x.val t]
    exact ih _ _

theorem short_arc_moment {δ : ℝ} (hd : 0 < δ ∧ δ ≤ Real.pi/4) (n : ℕ) (x : Point) :
    ‖pathIntegral (Real.pi-δ) n x (fun X => (↑(‖∑ i ∈ range n, (X i).val‖^2):ℂ))‖ ≤
      4 + 2 * n * δ^2 := by
  have hc : Real.cos (Real.pi-δ) ≤ 0 := by
    rw [Real.cos_pi_sub]
    exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hd.1,Real.pi_pos],
      by linarith [hd.2,Real.pi_pos]⟩)
  have h := free_arc_moment hc n x 0
  simp only [zero_add,arcMomentBound_empty,Real.sin_pi_sub] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by positivity)))

/-- The sum of a fixed coordinate over the initial vertices of the steps.
The terminal vertex of the arc is excluded. -/
def arcSumOp (β : ℝ) (e : Point) : List C(Point,ℂ) → Op
  | [] => 0
  | w::L => coordOp e * matrixWord β ((w::L).map vertexOp) +
      vertexOp w * fullStep β * arcSumOp β e L

private def sumWord (β : ℝ) (e : Point) : List C(Point,ℂ) → C(Point,ℂ) → C(Point,ℂ)
  | [], _ => 0
  | w::L, f => coordFun e * openWord β (w::L) f + w * average β (sumWord β e L f)

private def offsetWord (β : ℝ) (e : Point) (L : List C(Point,ℂ)) (f : C(Point,ℂ)) (t : Space) :=
  (↑⟪e.val,t⟫:ℂ) • openWord β L f + sumWord β e L f

private theorem sumWord_transform (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (e : Point) (L : List C(Point,ℂ)) (f : C(Point,ℂ)) :
    transformC (sumWord β e L f) = arcSumOp β e L (transformC f) := by
  induction L with
  | nil => simp [sumWord,arcSumOp]
  | cons w L ih =>
    have h : transformC (w * average β (sumWord β e L f)) =
        vertexOp w (fullStep β (transformC (sumWord β e L f))) :=
      (Weight.matrix_ofC _ _).symm.trans (by rw [fourier_average _ hb]; rfl)
    rw [sumWord,arcSumOp,map_add,transformC_coord,transformC_openWord _ hb,h,ih]
    rfl

private theorem offsetWord_cons (β : ℝ) (e : Point) (L : List C(Point,ℂ)) (w f : C(Point,ℂ))
    (t : Space) (x : Point) :
    offsetWord β e (w::L) f t x =
      w x * ∫ u, offsetWord β e L f (t+x.val) (neighbor x β u) ∂direction := by
  simp only [offsetWord,add_apply,smul_apply,smul_eq_mul,sumWord,openWord,
    mul_apply,average_apply,inner_add_right,Complex.ofReal_add,coordFun,ContinuousMap.coe_mk]
  rw [integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),integral_const_mul]
  ring

private theorem offsetWord_young {β : ℝ} (hc : Real.cos β ≤ 0) (e : Point)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ))
    (r : ℝ) (hr : 0 ≤ r) (x : Point) (t : Space) :
    2*r*‖offsetWord β e L f t x‖ ≤
      r^2*arcMomentBound β L.length t x + freeEndpoint β L.length (endpointNormSq f) x := by
  induction L generalizing x t with
  | nil =>
    simp only [offsetWord,openWord,sumWord,List.length_nil,freeEndpoint,add_zero,smul_apply,
      smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,endpointNormSq,ContinuousMap.coe_mk]
    have h₁ := abs_real_inner_le_norm e.val t
    rw [point_norm,one_mul] at h₁
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (f x)))
      (by positivity : 0 ≤ 2*r)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (arcMomentBound_zero hc t x) (sq_nonneg r),
      sq_nonneg (r*‖t‖-‖f x‖)]
  | cons w L ih =>
    have hL' : ∀ z ∈ L, ∀ y, ‖z y‖ ≤ 1 := fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hw := hL w List.mem_cons_self x
    rw [offsetWord_cons,norm_mul,List.length_cons,← arcMomentBound_succ,freeEndpoint_succ]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (norm_integral_le_integral_norm _)) (by positivity : 0 ≤ 2*r)).trans ?_
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (Continuous.integrable_of_hasCompactSupport (by unfold arcMomentBound; fun_prop)
        (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    exact integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by unfold arcMomentBound; fun_prop)
        (.of_compactSpace _)) (fun u => ih hL' _ _)

private theorem sumWord_sq {β : ℝ} (hc : Real.cos β ≤ 0) (e : Point)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ)) (x : Point) :
    ‖sumWord β e L f x‖^2 ≤ (4 + 2 * L.length * Real.sin β ^ 2) *
      freeEndpoint β L.length (endpointNormSq f) x := by
  have h : discrim (4 + 2 * L.length * Real.sin β ^ 2) (-2*‖sumWord β e L f x‖)
      (freeEndpoint β L.length (endpointNormSq f) x) ≤ 0 := by
    apply discrim_le_zero
    intro r
    have h₁ := offsetWord_young hc e L hL f |r| (abs_nonneg _) x 0
    simp only [offsetWord,inner_zero_right,Complex.ofReal_zero,add_apply,smul_apply,
      smul_eq_mul,zero_mul,zero_add,
      arcMomentBound_empty,sq_abs] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg (sumWord β e L f x))
    linarith
  unfold discrim at h
  linarith

theorem arcSumOp_bound {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hc : Real.cos β ≤ 0)
    (e : Point) (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) :
    ‖arcSumOp β e L‖ ≤ Real.sqrt (4 + 2 * L.length * Real.sin β ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    rw [← sumWord_transform β hb]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),transformC_norm_sq,transformC_norm_sq]
    change _ ≤ _ * ∫ x, endpointNormSq f x ∂uniform
    rw [← freeEndpoint_integral β L.length (endpointNormSq f),← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    exact .of_forall fun x => sumWord_sq hc e L hL f x

/-- The fluctuation of the squared norm is twice the scalar product of
the current vector with the centred increment. Its variance is at most
four times the squared norm times sin² β. -/
private theorem moment_four {β : ℝ} (n : ℕ) (t : Space) (x : Point) :
    (∫ u, arcMomentBound β (3*n) (t+x.val) (neighbor x β u) ^ 2 ∂direction) ≤
      arcMomentBound β (3*(n+1)) t x ^ 2 := by
  let c := Real.cos β
  let v := (1-c) • t + x.val
  let q := arcMomentBound β (3*n+1) t x
  let F (u : Circle) := arcMomentBound β (3*n) (t+x.val) (neighbor x β u)
  have h (u : Circle) : F u ^ 2 ≤ 2*q*F u + (8*q*Real.sin β^2-q^2) := by
    let y := (neighbor x β u).val - c • x.val
    have hy : ‖y‖^2 = Real.sin β^2 := by
      unfold y c
      rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,neighbor_inner,
        norm_smul,point_norm,point_norm,mul_one,Real.norm_eq_abs,sq_abs]
      linarith [Real.sin_sq_add_cos_sq β]
    have he : F u - q = 4 * ⟪v,y⟫ := by
      have ha : (1-Real.cos β) • (t+x.val) + (neighbor x β u).val = v + y := by
        unfold v y c
        rw [smul_add,sub_smul,one_smul]
        module
      unfold F q arcMomentBound
      rw [ha,norm_add_sq_real,hy,Nat.cast_add,Nat.cast_one]
      unfold v c
      ring
    have hq : 2*‖v‖^2 ≤ q := by
      unfold q arcMomentBound v c
      exact le_add_of_nonneg_right (by positivity)
    have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v y) 2
    rw [sq_abs,mul_pow,hy] at hb
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (Real.sin β)),congrArg (·^2) he]
  have hi : Integrable F direction := Continuous.integrable_of_hasCompactSupport
    (by unfold F arcMomentBound; fun_prop) (.of_compactSpace _)
  have he : (∫ u, F u ∂direction) = q := arcMomentBound_succ β (3*n) t x
  have ht : arcMomentBound β (3*(n+1)) t x = q + 4*Real.sin β^2 := by
    unfold q arcMomentBound
    push_cast
    ring
  have hq : 0 ≤ q := by unfold q arcMomentBound; positivity
  refine le_trans (integral_mono (Continuous.integrable_of_hasCompactSupport
    (by unfold arcMomentBound; fun_prop) (.of_compactSpace _))
    ((hi.const_mul (2*q)).add (integrable_const _)) h) ?_
  erw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,he,
    integral_const,probReal_univ,one_smul,ht]
  nlinarith [sq_nonneg (Real.sin β^2)]

/-- Two sums on the same segment, including the terms where both
coordinates are taken at the same vertex. -/
def arcDoubleOp (β : ℝ) (e d : Point) : List C(Point,ℂ) → Op
  | [] => 0
  | w::L => coordOp e * arcSumOp β d (w::L) +
      coordOp d * (vertexOp w * fullStep β * arcSumOp β e L) +
      vertexOp w * fullStep β * arcDoubleOp β e d L

private def doubleWord (β : ℝ) (e d : Point) : List C(Point,ℂ) → C(Point,ℂ) → C(Point,ℂ)
  | [], _ => 0
  | w::L, f => coordFun e * sumWord β d (w::L) f +
      coordFun d * (w * average β (sumWord β e L f)) + w * average β (doubleWord β e d L f)

private def shiftedDouble (β : ℝ) (e d : Point) (L : List C(Point,ℂ)) (f : C(Point,ℂ)) (t : Space) :=
  (↑⟪e.val,t⟫:ℂ) • offsetWord β d L f t + (↑⟪d.val,t⟫:ℂ) • sumWord β e L f + doubleWord β e d L f

private theorem doubleWord_transform (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (e d : Point) (L : List C(Point,ℂ)) (f : C(Point,ℂ)) :
    transformC (doubleWord β e d L f) = arcDoubleOp β e d L (transformC f) := by
  induction L with
  | nil => simp [doubleWord,arcDoubleOp]
  | cons w L ih =>
    have h (g : C(Point,ℂ)) : transformC (w * average β g) =
        vertexOp w (fullStep β (transformC g)) :=
      (Weight.matrix_ofC _ _).symm.trans (by rw [fourier_average _ hb]; rfl)
    rw [doubleWord,arcDoubleOp,map_add,map_add,transformC_coord,transformC_coord,h,h,
      sumWord_transform _ hb,sumWord_transform _ hb,ih]
    rfl

private theorem shiftedDouble_cons (β : ℝ) (e d : Point) (L : List C(Point,ℂ)) (w f : C(Point,ℂ))
    (t : Space) (x : Point) :
    shiftedDouble β e d (w::L) f t x =
      w x * ∫ u, shiftedDouble β e d L f (t+x.val) (neighbor x β u) ∂direction := by
  simp only [shiftedDouble,offsetWord,add_apply,smul_apply,smul_eq_mul,doubleWord,sumWord,openWord,
    mul_apply,average_apply,inner_add_right,Complex.ofReal_add,coordFun,ContinuousMap.coe_mk]
  have hi {g : Circle → ℂ} (hg : Continuous g) : Integrable g direction :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),integral_const_mul,
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),integral_const_mul,integral_const_mul]
  ring

private theorem shiftedDouble_young {β : ℝ} (hc : Real.cos β ≤ 0) (e d : Point)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ))
    (r : ℝ) (hr : 0 ≤ r) (x : Point) (t : Space) :
    2*r*‖shiftedDouble β e d L f t x‖ ≤
      r^2*arcMomentBound β (3*L.length) t x ^ 2 + freeEndpoint β L.length (endpointNormSq f) x := by
  induction L generalizing x t with
  | nil =>
    simp only [shiftedDouble,offsetWord,openWord,sumWord,doubleWord,List.length_nil,freeEndpoint,
      mul_zero,add_apply,smul_apply,smul_eq_mul,zero_apply,add_zero,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,endpointNormSq,ContinuousMap.coe_mk]
    have h₁ := abs_real_inner_le_norm e.val t
    have h₂ := abs_real_inner_le_norm d.val t
    rw [point_norm,one_mul] at h₁ h₂
    have h₃ := (mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg t)).trans
      ((sq ‖t‖).symm.le.trans (arcMomentBound_zero hc t x))
    rw [← mul_assoc |⟪e.val,t⟫|]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (f x)))
      (by positivity : 0 ≤ 2*r)).trans ?_
    nlinarith [sq_nonneg (r*arcMomentBound β 0 t x-‖f x‖)]
  | cons w L ih =>
    have hL' : ∀ z ∈ L, ∀ y, ‖z y‖ ≤ 1 := fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hw := hL w List.mem_cons_self x
    rw [shiftedDouble_cons,norm_mul,List.length_cons,freeEndpoint_succ]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (moment_four (β := β) L.length t x) (sq_nonneg r)) le_rfl)
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (norm_integral_le_integral_norm _)) (by positivity : 0 ≤ 2*r)).trans ?_
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (Continuous.integrable_of_hasCompactSupport (by unfold arcMomentBound; fun_prop)
        (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    exact integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by unfold arcMomentBound; fun_prop)
        (.of_compactSpace _)) (fun u => ih hL' _ _)

private theorem doubleWord_sq {β : ℝ} (hc : Real.cos β ≤ 0) (e d : Point)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ)) (x : Point) :
    ‖doubleWord β e d L f x‖^2 ≤ (4 + 2 * (↑(3*L.length:ℕ)) * Real.sin β ^ 2)^2 *
      freeEndpoint β L.length (endpointNormSq f) x := by
  have h : discrim ((4 + 2 * (↑(3*L.length:ℕ)) * Real.sin β ^ 2)^2) (-2*‖doubleWord β e d L f x‖)
      (freeEndpoint β L.length (endpointNormSq f) x) ≤ 0 := by
    apply discrim_le_zero
    intro r
    have h₁ := shiftedDouble_young hc e d L hL f |r| (abs_nonneg _) x 0
    simp only [shiftedDouble,inner_zero_right,Complex.ofReal_zero,add_apply,smul_apply,
      smul_eq_mul,zero_mul,zero_add,
      arcMomentBound_empty,sq_abs] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg (doubleWord β e d L f x))
    linarith
  unfold discrim at h
  linarith

theorem arcDoubleOp_bound {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (hc : Real.cos β ≤ 0)
    (e d : Point) (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) :
    ‖arcDoubleOp β e d L‖ ≤ (4 + 2 * (↑(3*L.length:ℕ)) * Real.sin β ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    rw [← doubleWord_transform β hb]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,transformC_norm_sq,transformC_norm_sq]
    change _ ≤ _ * ∫ x, endpointNormSq f x ∂uniform
    rw [← freeEndpoint_integral β L.length (endpointNormSq f),← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    exact .of_forall fun x => doubleWord_sq hc e d L hL f x

end Pendulum.Spherical
