module

public import Spherical.DifferencePath

/-!
# Mean square displacement on a short arc

The endpoint law of the unweighted open walk has first moment
cos(β)^m times the initial unit vector. This computes the mean square
displacement exactly, also when the sign of the endpoint is reversed.
A conditional Cauchy–Schwarz estimate then controls the same displacement
inserted in an operator word with arbitrary contractive multipliers.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame
open scoped RealInnerProductSpace

def realAverage (β : ℝ) (f : C(Point,ℝ)) : C(Point,ℝ) :=
  ⟨fun x => ∫ u, f (neighbor x β u) ∂direction, by
    have h : Continuous (fun x => ∫ u, (f (neighbor x β u):ℂ) ∂direction) :=
      avgFun_continuous β (Complex.continuous_ofReal.comp f.continuous)
    simp_rw [integral_complex_ofReal] at h
    simpa [Function.comp_def] using Complex.continuous_re.comp h⟩

/-- Conditional expectation of a real test on the free endpoint. -/
def freeEndpoint (β : ℝ) : ℕ → C(Point,ℝ) → C(Point,ℝ)
  | 0, f => f
  | n+1, f => realAverage β (freeEndpoint β n f)

theorem freeEndpoint_succ (β : ℝ) (n : ℕ) (f : C(Point,ℝ)) (x : Point) :
    freeEndpoint β (n+1) f x = ∫ u, freeEndpoint β n f (neighbor x β u) ∂direction := rfl

theorem freeEndpoint_integral (β : ℝ) (n : ℕ) (f : C(Point,ℝ)) :
    (∫ x, freeEndpoint β n f x ∂uniform) = ∫ x, f x ∂uniform := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g := freeEndpoint β n f
    have hi : Integrable g uniform :=
      g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj : Integrable (fun p : Point × Circle => g (neighbor p.1 β p.2)) (uniform.prod direction) :=
      ((neighbor_preserving β).integrable_comp hi.aestronglyMeasurable).mpr hi
    rw [← ih]
    conv_rhs => rw [← (neighbor_preserving β).map_eq]
    erw [integral_map (neighbor_measurable β).aemeasurable (by
      rw [(neighbor_preserving β).map_eq]; exact hi.aestronglyMeasurable), integral_prod _ hj]
    rfl

theorem average_dot_vector (β : ℝ) (e : Space) (x : Point) :
    (∫ u, ⟪(neighbor x β u).val,e⟫ ∂direction) = Real.cos β * ⟪x.val,e⟫ := by
  let g := fun u : Circle => ⟪(frame x).val (tangent u),e⟫
  have h := integral_mul_left_eq_self (μ := direction) g (-1)
  have hneg (u : Circle) : g (-1 * u) = -g u := by
    have ht : tangent (↑((-1 : Circle) * u) : ℂ) = -tangent u := by
      simp [tangent, add_comm]
    simp only [g,ht,map_neg,inner_neg_left]
  simp_rw [hneg,integral_neg] at h
  have hz : (∫ u, g u ∂direction) = 0 := by linarith
  simp_rw [neighbor_val,inner_add_left,real_inner_smul_left]
  have hi : Integrable (fun u => Real.sin β * g u) direction :=
    Continuous.integrable_of_hasCompactSupport (by unfold g; fun_prop) (.of_compactSpace _)
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul,hz,mul_zero,add_zero]

def displacementSq (s : ℝ) (y : Point) : C(Point,ℝ) :=
  ⟨fun z => ‖z.val - s • y.val‖^2,by fun_prop⟩

theorem freeEndpoint_displacement (β s : ℝ) (hs : s^2 = 1) (n : ℕ) (x y : Point) :
    freeEndpoint β n (displacementSq s y) x =
      2 - 2 * s * Real.cos β ^ n * ⟪x.val,y.val⟫ := by
  induction n generalizing x with
  | zero =>
    change ‖x.val - s • y.val‖^2 = _
    rw [norm_sub_sq_real,norm_smul,point_norm,point_norm,mul_one,Real.norm_eq_abs,
      sq_abs,hs,real_inner_smul_right]
    ring
  | succ n ih =>
    rw [freeEndpoint_succ]
    simp_rw [ih]
    rw [integral_sub (integrable_const _) (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)),integral_const,probReal_univ,one_smul,
      integral_const_mul,average_dot_vector,pow_succ]
    ring

/-- Open operator word on continuous tests with one multiplier per step. -/
def openWord (β : ℝ) : List C(Point,ℂ) → C(Point,ℂ) → C(Point,ℂ)
  | [], f => f
  | w::L, f => w * average β (openWord β L f)

theorem transformC_openWord (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (L : List C(Point,ℂ)) (f : C(Point,ℂ)) :
    transformC (openWord β L f) = matrixWord β (L.map vertexOp) (transformC f) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    change transformC (w * average β (openWord β L f)) =
      vertexOp w (fullStep β (matrixWord β (L.map vertexOp) (transformC f)))
    rw [← ih]
    exact (Weight.matrix_ofC _ _).symm.trans (by rw [fourier_average _ hb]; rfl)


private theorem openWord_young (β : ℝ) (L : List C(Point,ℂ))
    (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ)) (g h : C(Point,ℝ))
    (r : ℝ) (hr : 0 ≤ r) (hf : ∀ x, 2*r*‖f x‖ ≤ r^2*g x + h x) (x : Point) :
    2*r*‖openWord β L f x‖ ≤ r^2*freeEndpoint β L.length g x + freeEndpoint β L.length h x := by
  induction L generalizing x with
  | nil => exact hf x
  | cons w L ih =>
    have hL' : ∀ z ∈ L, ∀ y, ‖z y‖ ≤ 1 := fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hw := hL w List.mem_cons_self x
    rw [openWord,mul_apply,norm_mul,average_apply,List.length_cons,freeEndpoint_succ,
      freeEndpoint_succ]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (norm_integral_le_integral_norm _)) (by positivity : 0 ≤ 2*r)).trans ?_
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    exact integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (fun u => ih hL' _)

/-- Conditional Cauchy–Schwarz bound. The multipliers cost no factor
when their absolute values are at most one. -/
theorem openWord_cauchy (β : ℝ) (L : List C(Point,ℂ))
    (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (f : C(Point,ℂ)) (g h : C(Point,ℝ))
    (hf : ∀ r : ℝ, 0 ≤ r → ∀ x, 2*r*‖f x‖ ≤ r^2*g x + h x) (x : Point) :
    ‖openWord β L f x‖^2 ≤ freeEndpoint β L.length g x * freeEndpoint β L.length h x := by
  have hc : discrim (freeEndpoint β L.length g x) (-2*‖openWord β L f x‖)
      (freeEndpoint β L.length h x) ≤ 0 := by
    apply discrim_le_zero
    intro r
    have h₁ := openWord_young β L hL f g h |r| (abs_nonneg r) (hf _ (abs_nonneg _)) x
    rw [sq_abs] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg (openWord β L f x))
    linarith
  unfold discrim at hc
  linarith

private theorem openWord_sub (β : ℝ) (L : List C(Point,ℂ))
    (f g : C(Point,ℂ)) (z : ℂ) (x : Point) :
    openWord β L (f - z • g) x = openWord β L f x - z * openWord β L g x := by
  induction L generalizing x with
  | nil => rfl
  | cons w L ih =>
    simp only [openWord,mul_apply,average_apply,ih]
    rw [integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
      integral_const_mul]
    ring

def endpointNormSq (f : C(Point,ℂ)) : C(Point,ℝ) := ⟨fun x => ‖f x‖^2,by fun_prop⟩

private theorem component_bound (e x y : Point) (s : ℝ) :
    ‖coordFun e y - (s:ℂ)*coordFun e x‖ ≤ ‖y.val - s • x.val‖ := by
  change ‖(↑⟪e.val,y.val⟫ : ℂ) - ↑s*↑⟪e.val,x.val⟫‖ ≤ _
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← real_inner_smul_right,← inner_sub_right]
  simpa only [point_norm,one_mul] using abs_real_inner_le_norm e.val (y.val - s • x.val)

theorem openWord_displacement (β s : ℝ) (hs : s^2 = 1) (L : List C(Point,ℂ))
    (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (e : Point) (f : C(Point,ℂ)) (x : Point) :
    ‖openWord β L (coordFun e * f) x -
      (s:ℂ) * (coordFun e x * openWord β L f x)‖^2 ≤
        (2-2*s*Real.cos β ^ L.length) * freeEndpoint β L.length (endpointNormSq f) x := by
  have h := fun hf => openWord_cauchy β L hL (coordFun e * f - ((s:ℂ)*coordFun e x) • f)
    (displacementSq s x) (endpointNormSq f) hf x
  rw [openWord_sub,freeEndpoint_displacement _ _ hs,real_inner_self_eq_norm_sq,point_norm,
    one_pow,mul_one,mul_assoc (s:ℂ) (coordFun e x)] at h
  apply h
  intro r hr y
  simp only [sub_apply,mul_apply,smul_apply,smul_eq_mul,← sub_mul,norm_mul,
    displacementSq,endpointNormSq,ContinuousMap.coe_mk]
  have h₁ := mul_le_mul_of_nonneg_right (component_bound e x y s) (norm_nonneg (f y))
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*r)).trans
    (by nlinarith [sq_nonneg (r*‖y.val - s • x.val‖-‖f y‖)])


/-- The operator estimate requires no regularity of the phases beyond
continuity and no bound on their field strengths. -/
theorem short_displacement (β s : ℝ) (hb : 0 < β ∧ β < Real.pi) (hs : s^2 = 1)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (e : Point) :
    ‖matrixWord β (L.map vertexOp) * coordOp e -
      (s:ℂ) • (coordOp e * matrixWord β (L.map vertexOp))‖ ≤
      Real.sqrt (2-2*s*Real.cos β ^ L.length) := by
  have h0 : 0 ≤ 2-2*s*Real.cos β ^ L.length := by
    have hc := pow_le_one₀ (abs_nonneg (Real.cos β)) (Real.abs_cos_le_one β) (n := L.length)
    have hs' : |s| = 1 := by nlinarith [sq_abs s,abs_nonneg s]
    rw [← abs_pow] at hc
    have ht := le_abs_self (s * Real.cos β ^ L.length)
    rw [abs_mul,hs',one_mul] at ht
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    let F := openWord β L (coordFun e * f) - (s:ℂ) • (coordFun e * openWord β L f)
    have h : (matrixWord β (L.map vertexOp) * coordOp e -
        (s:ℂ) • (coordOp e * matrixWord β (L.map vertexOp))) (transformC f) =
        transformC F := by
      unfold F
      rw [map_sub,map_smul,transformC_openWord _ hb,transformC_coord,
        transformC_coord,transformC_openWord _ hb]
      rfl
    rw [h]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h0,transformC_norm_sq,transformC_norm_sq]
    change _ ≤ _ * ∫ x, endpointNormSq f x ∂uniform
    rw [← freeEndpoint_integral β L.length (endpointNormSq f),← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    exact .of_forall fun x => openWord_displacement β s hs L hL e f x

theorem short_displacement_radius {δ : ℝ} (hd : 0 ≤ δ) (m : ℕ) :
    Real.sqrt (2-2*Real.cos δ ^ m) ≤ δ * Real.sqrt m := by
  have hc : 2 - 2*Real.cos δ ≤ δ^2 := by
    linarith [cos_half_eq δ,Real.sin_sq_le_sq (x := δ / 2)]
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨by positivity,?_⟩
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := pow_le_one₀ (abs_nonneg (Real.cos δ)) (Real.abs_cos_le_one δ) (n := n)
    rw [← abs_pow] at h
    nlinarith [(le_abs_self (Real.cos δ ^ n)).trans h,Real.cos_le_one δ]

theorem short_open_arc (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (e : Point) :
    ‖matrixWord δ (L.map vertexOp) * coordOp e -
      coordOp e * matrixWord δ (L.map vertexOp)‖ ≤ δ * Real.sqrt L.length := by
  have h := short_displacement δ 1 hd (by norm_num) L hL e
  simp only [Complex.ofReal_one,one_smul,mul_one] at h
  exact h.trans (short_displacement_radius hd.1.le _)

theorem short_physical_arc (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (L : List C(Point,ℂ)) (hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1) (e : Point) :
    ‖matrixWord (Real.pi-δ) (L.map vertexOp) * coordOp e -
      (-1:ℂ)^L.length • (coordOp e * matrixWord (Real.pi-δ) (L.map vertexOp))‖ ≤
      δ * Real.sqrt L.length := by
  have hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]
  have hs : ((-1:ℝ)^L.length)^2 = 1 := by rw [sq,← mul_pow]; simp
  have h := short_displacement (Real.pi-δ) _ hb hs L hL e
  rw [Real.cos_pi_sub,mul_assoc,← mul_pow,neg_one_mul,neg_neg] at h
  push_cast at h
  exact h.trans (short_displacement_radius hd.1.le _)


/-- The field on the short arc need not remain bounded. The estimate
also holds when there are no intervening steps. -/
theorem short_phase_arc (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) (m : ℕ) (e : Point) :
    ‖physicalStep (Real.pi-δ) a ^ m * coordOp e -
      (-1:ℂ)^m • (coordOp e * physicalStep (Real.pi-δ) a ^ m)‖ ≤ δ * Real.sqrt m := by
  let L := List.replicate m (phaseFun (2*a))
  have hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1 := by
    intro w hw x
    rw [(List.mem_replicate.mp hw).2]
    simp [phaseFun_apply,Complex.norm_exp,scale]
  have h := short_physical_arc δ hd L hL e
  have he : vertexOp (phaseFun (2*a)) = phase (2*a) := phase_matrix _
  simpa only [L,List.map_replicate,he,physical_word,List.length_replicate] using h

end Pendulum.Spherical
