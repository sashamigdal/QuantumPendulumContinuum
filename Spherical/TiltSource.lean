module

public import Spherical.Tilting

/-!
# A finite common source in any direction

A source couples to every physical vertex in direction e. After
centering the phases on each step, the common source cancels at
both marks, leaving the original polar boundary phases.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory NormedSpace Finset
open scoped RealInnerProductSpace

local instance tiltSourceRatOp : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
local instance tiltSourceRatMap : NormedAlgebra ℚ C(Point,ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ C(Point,ℂ)

def tiltFun (e : Point) (a z : ℝ) : C(Point,ℂ) :=
  exp (scale a • Zfun + scale z • coordFun e)

theorem tiltFun_apply (e : Point) (a z : ℝ) (x : Point) :
    tiltFun e a z x = Complex.exp (scale a * height x + scale z * ↑⟪e.val,x.val⟫) := by
  rw [tiltFun,Complex.exp_eq_exp_ℂ]
  exact map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (show Continuous (fun f : C(Point,ℂ) => f x) by fun_prop) _

private theorem transform_tilt_power (e : Point) (a z : ℝ) (f : C(Point,ℂ)) (n : ℕ) :
    transformC ((scale a • Zfun + scale z • coordFun e)^n * f) =
      (tiltGenerator e a z ^ n) (transformC f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul,
      map_smul, pow_succ',transformC_coord]
    have h (g : C(Point,ℂ)) : transformC (Zfun * g) = latitude (transformC g) := fourier_height g
    rw [h,ih]
    rfl

theorem tiltPhase_matrix (e : Point) (a z : ℝ) :
    vertexOp (tiltFun e a z) = tiltPhase e a z := by
  apply matrix_ext
  intro i
  rw [← fourier_mode,vertexOp,Weight.matrix_ofC]
  let f := mode i
  let V := scale a • Zfun + scale z • coordFun e
  let R := transformC.comp (ContinuousLinearMap.mul ℂ _ f)
  let E : Op →L[ℂ] Modes := ContinuousLinearMap.apply ℂ Modes (transformC f)
  have hR := R.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) V)
  have hE := E.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (tiltGenerator e a z))
  have he (n : ℕ) : R ((n.factorial : ℂ)⁻¹ • V^n) =
      E ((n.factorial : ℂ)⁻¹ • (tiltGenerator e a z)^n) := by
    rw [map_smul,map_smul]
    congr 1
    change transformC (f * _) = _
    rw [mul_comm,transform_tilt_power]
    rfl
  rw [mul_comm]
  exact (hR.congr_fun (fun n => (he n).symm)).unique hE

theorem parity_tiltPhase (e : Point) (a z : ℝ) :
    parity * tiltPhase e a z = tiltPhase e (-a) (-z) * parity := by
  have h : SemiconjBy parity (tiltGenerator e a z) (tiltGenerator e (-a) (-z)) := by
    rw [SemiconjBy,tiltGenerator_neg,tiltGenerator,generator,mul_add,mul_smul_comm,mul_smul_comm,
      parity_latitude,parity_coord,neg_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_neg,
      smul_neg,neg_add]
  exact h.exp_right

theorem tiltPhase_commute (e : Point) (a z : ℝ) (F : C(Point,ℂ)) :
    vertexOp F * tiltPhase e a z = tiltPhase e a z * vertexOp F := by
  rw [← tiltPhase_matrix,← vertexOp_mul,← vertexOp_mul,mul_comm]

theorem tiltPhase_cancel (e : Point) (a z : ℝ) :
    tiltPhase e a z * tiltPhase e (-a) (-z) = 1 := by
  rw [tiltPhase,tiltPhase,tiltGenerator_neg]
  simpa using exp_cancel (tiltGenerator e a z) 1

private theorem tiltPhase_difference (e : Point) (a b z : ℝ) :
    tiltPhase e (-a) (-z) * tiltPhase e b z = phase (b-a) := by
  rw [← tiltPhase_matrix,← tiltPhase_matrix,← vertexOp_mul,← phase_matrix]
  apply congrArg vertexOp
  ext x
  rw [mul_apply,tiltFun_apply,tiltFun_apply,phaseFun_apply,← Complex.exp_add]
  congr 1
  unfold scale
  push_cast
  ring

private theorem tiltPhase_double (e : Point) (a z : ℝ) :
    tiltPhase e a z * tiltPhase e a z = tiltPhase e (2*a) (2*z) := by
  rw [← tiltPhase_matrix,← tiltPhase_matrix,← vertexOp_mul]
  apply congrArg vertexOp
  ext x
  rw [mul_apply,tiltFun_apply,tiltFun_apply,← Complex.exp_add]
  congr 1
  unfold scale
  push_cast
  ring

private def tiltStep (e : Point) (β a z : ℝ) := tiltPhase e (2*a) (2*z) * fullStep β

private def tiltSymm (e : Point) (β a z : ℝ) := tiltPhase e a z * fullStep β * tiltPhase e a z

private theorem tilt_power (e : Point) (β a z : ℝ) (j : ℕ) :
    tiltStep e β a z ^ j = tiltPhase e a z * tiltSymm e β a z ^ j * tiltPhase e (-a) (-z) := by
  induction j with
  | zero => simp [tiltPhase_cancel]
  | succ j ih =>
    rw [pow_succ,pow_succ,ih,tiltStep,← tiltPhase_double e a z]
    simp only [tiltSymm,mul_assoc]
    have h : tiltPhase e (-a) (-z) * tiltPhase e a z = 1 := by simpa using tiltPhase_cancel e (-a) (-z)
    rw [← mul_assoc (tiltPhase e (-a) (-z)),h,one_mul,tiltPhase_cancel,mul_one]

private theorem tilt_even (e : Point) (a z : ℝ) {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) :
    tiltSymm e (Real.pi-d) a z = tiltForward e d a z * parity ∧
    parity * tiltSymm e (Real.pi-d) a z = tiltForward e d (-a) (-z) := by
  have hd' : 0 < d ∧ d < Real.pi := ⟨hd.1,by linarith [hd.1,hd.2]⟩
  constructor
  · rw [tiltSymm,fullStep_parity _ hd',fullStep_eq_step _ hd,tiltForward]
    simp only [mul_assoc,parity_tiltPhase]
  · rw [tiltSymm,← mul_assoc,← mul_assoc,parity_tiltPhase,mul_assoc _ parity,parity_fullStep _ hd',
      fullStep_eq_step _ hd,tiltForward,neg_neg,neg_neg]

private theorem tilt_square (e : Point) (a z : ℝ) {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) :
    tiltSymm e (Real.pi-d) a z ^ 2 = tiltPair e d a z := by
  rw [sq]
  conv_lhs => lhs; rw [(tilt_even e a z hd).1]
  rw [mul_assoc,(tilt_even e a z hd).2,tiltPair]

private theorem tilt_split {N m : ℕ} {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) (he : Even N)
    (hn : m < N) (e : Point) (a b z : ℝ) (F : Op) :
    tiltSymm e (Real.pi-d) a z ^ m * (F * phase (b-a)) * tiltSymm e (Real.pi-d) b z ^ (N-m) =
      tiltPair e d a z ^ (m/2) * tiltJoin (evenMark m) e F d a b z *
        tiltPair e d b z ^ ((N-m)/2) := by
  have hn' := Nat.even_iff.mp he
  by_cases h : m%2 = 0
  · simp only [evenMark,h,tiltJoin,decide_true,ite_true,secondFieldMark,secondPhaseArg,neg_sub]
    rw [← tilt_square e a z hd,← tilt_square e b z hd,← pow_mul,← pow_mul,
      show 2*(m/2)=m by omega,show 2*((N-m)/2)=N-m by omega]
  · have hh : tiltSymm e (Real.pi-d) a z ^ m =
        tiltPair e d a z ^ (m/2) * (tiltForward e d a z * parity) := by
      rw [← (tilt_even e a z hd).1,← tilt_square e a z hd,← pow_mul,← pow_succ,
        show 2*(m/2)+1=m by omega]
    have hh' : tiltSymm e (Real.pi-d) b z ^ (N-m) =
        tiltSymm e (Real.pi-d) b z * tiltPair e d b z ^ ((N-m)/2) := by
      rw [← tilt_square e b z hd,← pow_mul,← pow_succ',show 2*((N-m)/2)+1=N-m by omega]
    have hp : parity * phase (a-b) * tiltForward e d (-b) (-z) =
        phase (b-a) * tiltSymm e (Real.pi-d) b z := by
      rw [parity_phase,neg_sub,mul_assoc,← (tilt_even e b z hd).2,← mul_assoc parity,parity_involution,
        one_mul]
    rw [hh,hh',show evenMark m = false by simp [evenMark,h],← mul_assoc]
    simp only [tiltJoin,Bool.false_eq_true,ite_false,secondFieldMark,secondPhaseArg]
    congr 1
    simp only [mul_assoc] at hp ⊢
    rw [← hp]


private def tiltFactors (N m : ℕ) (e : Point) (a b z : ℝ) (A F : C(Point,ℂ)) (i : Fin N) :=
  (if i.val = 0 then A else 1) * (if i.val = m then F else 1) *
    tiltFun e (2 * (if i.val < m then a else b)) (2*z)

private theorem tilt_product {N m : ℕ} (e : Point) (a b z : ℝ) (A F : C(Point,ℂ)) (X : Polygon N)
    (hn : m < N) :
    (∏ i, tiltFactors N m e a b z A F i (X i)) =
      Complex.exp (↑z * (Complex.I * ↑(directionSum N e X))) *
        (A (cyclePolygon N X 0) * F (cyclePolygon N X m) * vertexPhase N m a b north X) := by
  simp only [tiltFactors,mul_apply,prod_mul_distrib,prod_at X 0 (by omega),prod_at X m hn]
  rw [mul_left_comm]
  congr 1
  simp only [vertexPhase,ContinuousMap.coe_mk,directionSum,Complex.ofReal_sum,Finset.mul_sum,
    Complex.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [tiltFun_apply,← Complex.exp_add,show ⟪north.val,(X i).val⟫ = height (X i) from axis_inner 0 _]
  congr 1
  unfold scale
  push_cast
  ring

private theorem tilt_list {N m : ℕ} (e : Point) (a b z : ℝ) (A F : C(Point,ℂ))
    (hm : 2 ≤ m) (hn : m < N) :
    List.ofFn (tiltFactors N m e a b z A F) =
      (A * tiltFun e (2*a) (2*z)) :: (List.replicate (m-1) (tiltFun e (2*a) (2*z)) ++
          (F * tiltFun e (2*b) (2*z)) :: List.replicate (N-m-1) (tiltFun e (2*b) (2*z))) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hi'
  rw [List.getElem_ofFn]
  cases i with
  | zero => simp [tiltFactors,show 0 < m by omega,show 0 ≠ m by omega]
  | succ i =>
    rw [List.getElem_cons_succ,List.getElem_append]
    split
    next h =>
      rw [List.length_replicate] at h
      simp [tiltFactors,show i+1 < m by omega,show i+1 ≠ m by omega]
    next h =>
      rw [List.length_replicate] at h
      rw [List.getElem_cons]
      split
      next h' =>
        rw [List.length_replicate] at h'
        simp [tiltFactors,show i+1 = m by omega,show m ≠ 0 by omega]
      next h' =>
        rw [List.length_replicate] at h'
        simp [tiltFactors,show ¬ i+1 < m by omega,show i+1 ≠ m by omega]

private theorem tilt_word {N m : ℕ} (β : ℝ) (e : Point) (a b z : ℝ) (A F : C(Point,ℂ))
    (hm : 2 ≤ m) (hn : m < N) :
    walkMatrix β (List.ofFn fun i => Weight.ofC (tiltFactors N m e a b z A F i)) =
      vertexOp A * (tiltStep e β a z ^ m * vertexOp F * tiltStep e β b z ^ (N-m)) := by
  have eo : (List.ofFn fun i => Weight.ofC (tiltFactors N m e a b z A F i)) =
      List.map Weight.ofC (List.ofFn (tiltFactors N m e a b z A F)) := by rw [List.map_ofFn]; rfl
  have hw (u : ℝ) (j : ℕ) :
      matrixWord β (List.replicate j (tiltPhase e (2*u) (2*z))) = tiltStep e β u z ^ j := by
    induction j with
    | zero => simp [matrixWord]
    | succ j ih => rw [List.replicate_succ,matrixWord,ih,pow_succ']; rfl
  rw [eo,walkMatrix,tilt_list _ _ _ _ _ _ hm hn,List.map_map]
  have ee : Weight.matrix ∘ Weight.ofC = vertexOp := rfl
  rw [ee]
  simp only [List.map_cons,List.map_replicate,List.map_append,vertexOp_mul,tiltPhase_matrix,
    matrixWord,matrixWord_append,hw]
  have h₁ : tiltStep e β a z ^ m = tiltStep e β a z * tiltStep e β a z ^ (m-1) := by
    rw [← pow_succ',show m-1+1=m by omega]
  have h₂ : tiltStep e β b z ^ (N-m) = tiltStep e β b z * tiltStep e β b z ^ (N-m-1) := by
    rw [← pow_succ',show N-m-1+1=N-m by omega]
  rw [h₁,h₂]
  simp only [tiltStep,mul_assoc]

private theorem tilt_trace {N m : ℕ} {d : ℝ} (e : Point) (a b z : ℝ) (A F : C(Point,ℂ))
    (hd : 0 < d ∧ d ≤ Real.pi/4) (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) :
    diagonalTrace (walkMatrix (Real.pi-d) (List.ofFn fun i =>
      Weight.ofC (tiltFactors N m e a b z A F i))) =
      tiltTrace (evenMark m) e (vertexOp F) (vertexOp A) N m d a b z := by
  let W := tiltStep e (Real.pi-d) a z ^ m * vertexOp F * tiltStep e (Real.pi-d) b z ^ (N-m)
  have hh : TraceClass W := by
    have hb := source_angle (δ := d) ⟨hd.1,by linarith [hd.1,hd.2]⟩
    have h : TraceClass (walkMatrix (Real.pi-d) (List.ofFn fun i =>
        Weight.ofC (tiltFactors N m e a b z 1 F i))) := matrixWord_class _ hb _ (by simpa)
    rwa [tilt_word _ _ _ _ _ _ _ hm hn,show vertexOp 1 = 1 from Weight.matrix_one,one_mul] at h
  have hq : diagonalTrace (vertexOp A * W) =
      diagonalTrace (tiltPhase e (-a) (-z) * (W * vertexOp A * tiltPhase e a z)) := by
    rw [hh.cyclic,((hh.right _).right _).cyclic,mul_assoc _ (tiltPhase e a z),tiltPhase_cancel,
      mul_one]
  have ha : tiltPhase e (-a) (-z) * tiltPhase e a z = 1 := by
    simpa using tiltPhase_cancel e (-a) (-z)
  rw [tilt_word _ _ _ _ _ _ _ hm hn,hq,tiltTrace,← tilt_split hd he hn]
  unfold W
  rw [tilt_power,tilt_power]
  simp only [mul_assoc]
  rw [← mul_assoc (tiltPhase e (-a) (-z)),ha,one_mul,
    tiltPhase_commute e a z A,← mul_assoc (tiltPhase e (-b) (-z)),tiltPhase_difference,
    ← vertexOp_phase,← mul_assoc (vertexOp F),tiltPhase_commute,
    ← mul_assoc (tiltPhase e (-a) (-z)),← mul_assoc (tiltPhase e (-a) (-z)),tiltPhase_difference,
    ← vertexOp_phase]
  simp only [mul_assoc]

/-- The common vector source acts on all vertices, including both marks.
The marked functions remain in their original physical coordinates. -/
theorem tilt_source_trace {N m : ℕ} (β h : ℝ) (A F : C(Point,ℂ)) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hd : Real.pi-β ≤ Real.pi/4) (he : Even N) (hs : 6 ≤ N)
    (hm : 2 ≤ m) (hn : m < N) (c : ℝ) :
    sourceIntegral β hb N hs (endpointObservable N m β h A F) e (c:ℂ) =
      tiltTrace (evenMark m) e (vertexOp F) (vertexOp A) N m (Real.pi-β)
        (coupling N m β h) (coupling N (N-m) β (-h)) c := by
  have hq := tilt_trace e (coupling N m β h) (coupling N (N-m) β (-h)) c A F
    ⟨sub_pos.mpr hb.2,hd⟩ he hs hm hn
  rw [sub_sub_cancel,← closedWalk_trace _ hb _ (by simpa),← closedPathMeasure_product] at hq
  rw [sourceIntegral,← hq]
  refine integral_congr_ae (.of_forall fun X => ?_)
  dsimp only
  rw [tilt_product _ _ _ _ _ _ _ hn,vertexPhase_physical _ _ _ _ _ hn.le]
  rfl

end Pendulum.Spherical
