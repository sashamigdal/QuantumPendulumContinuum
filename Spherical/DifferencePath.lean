module

public import Spherical.DifferenceMarked
public import Spherical.MeanSource

/-!
# Three finite vertex factors

At the start of the first arc insert functions of the first two
vertices. Insert a third function at the start of the second arc.
The resulting product of transfer operators keeps the three
multipliers in their order on the path. Conjugating the complete
word by the second half phase puts the first endpoint phase on
the left.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset ContinuousLinearMap
open scoped RealInnerProductSpace

abbrev vertexOp (A : C(Point,ℂ)) := (Weight.ofC A).matrix

theorem vertexOp_mul (f g : C(Point,ℂ)) :
    vertexOp (f*g) = vertexOp f * vertexOp g := by
  apply matrix_ext
  intro i
  rw [← fourier_mode, mul_apply_eq_comp]
  simp only [vertexOp,Weight.matrix_ofC,mul_assoc]

theorem vertexOp_phase (f : C(Point,ℂ)) (a : ℝ) :
    vertexOp f * phase a = phase a * vertexOp f := by
  rw [← phase_matrix]
  exact (vertexOp_mul _ _).symm.trans (by rw [mul_comm f]; exact vertexOp_mul _ _)

theorem prod_at {N : ℕ} (X : Polygon N) (j : ℕ) (hj : j < N) (F : C(Point,ℂ)) :
    (∏ i : Fin N, (if i.val = j then F else 1) (X i)) = F (cyclePolygon N X j) := by
  have he (i : Fin N) : i.val = j ↔ i = ⟨j,hj⟩ := by simp [Fin.ext_iff]
  rw [Finset.prod_eq_single_of_mem (⟨j,hj⟩ : Fin N) (mem_univ _) (by
    intro i _ hi; simp [he,hi])]
  simp [cyclePolygon,Nat.mod_eq_of_lt hj,hj]

private def threeFactors (N m : ℕ) (a b : ℝ) (A B F : C(Point,ℂ)) (i : Fin N) :=
  (if i.val = 0 then A else 1) * (if i.val = 1 then B else 1) *
    (if i.val = m then F else 1) * phaseFun (2 * (if i.val < m then a else b))

private theorem three_product {N m : ℕ} (a b : ℝ) (A B F : C(Point,ℂ)) (X : Polygon N)
    (hm : 2 ≤ m) (hn : m < N) :
    (∏ i, threeFactors N m a b A B F i (X i)) =
      A (cyclePolygon N X 0) * B (cyclePolygon N X 1) * F (cyclePolygon N X m) *
        vertexPhase N m a b north X := by
  simp only [threeFactors,mul_apply,prod_mul_distrib,prod_at X 0 (by omega),
    prod_at X 1 (by omega),prod_at X m hn]
  simp only [vertexPhase,ContinuousMap.coe_mk,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [phaseFun_apply, show ⟪north.val,(X i).val⟫ = height (X i) from axis_inner 0 _]
  congr 1
  unfold scale
  push_cast
  ring

private theorem three_list {N m : ℕ} (a b : ℝ) (A B F : C(Point,ℂ))
    (hm : 2 ≤ m) (hn : m < N) :
    List.ofFn (threeFactors N m a b A B F) =
      (A * phaseFun (2*a)) :: (B * phaseFun (2*a)) ::
        (List.replicate (m-2) (phaseFun (2*a)) ++
          (F * phaseFun (2*b)) :: List.replicate (N-m-1) (phaseFun (2*b))) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hi'
  rw [List.getElem_ofFn]
  cases i with
  | zero => simp [threeFactors,show 0 < m by omega,show 0 ≠ m by omega]
  | succ i =>
    cases i with
    | zero => simp [threeFactors,show 1 < m by omega,show 1 ≠ m by omega]
    | succ i =>
      rw [List.getElem_cons_succ,List.getElem_cons_succ,List.getElem_append]
      split
      next h =>
        rw [List.length_replicate] at h
        simp [threeFactors,show i+1+1 < m by omega,show i+1+1 ≠ m by omega]
      next h =>
        rw [List.length_replicate] at h
        rw [List.getElem_cons]
        split
        next h' =>
          rw [List.length_replicate] at h'
          simp [threeFactors,show i+1+1 = m by omega,show m ≠ 0 by omega,show m ≠ 1 by omega]
        next h' =>
          rw [List.length_replicate] at h'
          simp [threeFactors,show ¬ i+1+1 < m by omega,show i+1+1 ≠ m by omega]

/-- A vertex phase followed by an ordinary step of the physical walk. -/
def physicalStep (β a : ℝ) := phase (2*a) * fullStep β

theorem physical_word (β a : ℝ) (j : ℕ) :
    matrixWord β (List.replicate j (phase (2*a))) = physicalStep β a ^ j := by
  induction j with
  | zero => simp [matrixWord]
  | succ j ih => rw [List.replicate_succ,matrixWord,ih,pow_succ']; rfl

def physicalThree (N m : ℕ) (β a b : ℝ) (A B F : Op) :=
  A * physicalStep β a * (B * physicalStep β a * (physicalStep β a ^ (m-2) *
    (F * physicalStep β b ^ (N-m))))

private theorem three_word {N m : ℕ} (β a b : ℝ) (A B F : C(Point,ℂ))
    (hm : 2 ≤ m) (hn : m < N) :
    walkMatrix β (List.ofFn fun i => Weight.ofC (threeFactors N m a b A B F i)) =
      physicalThree N m β a b (vertexOp A) (vertexOp B) (vertexOp F) := by
  have eo : (List.ofFn fun i => Weight.ofC (threeFactors N m a b A B F i)) =
      List.map Weight.ofC (List.ofFn (threeFactors N m a b A B F)) := by rw [List.map_ofFn]; rfl
  rw [eo,walkMatrix,three_list _ _ _ _ _ hm hn,List.map_map]
  have ee : Weight.matrix ∘ Weight.ofC = vertexOp := rfl
  rw [ee]
  have h (c : ℝ) : vertexOp (phaseFun c) = phase c := phase_matrix _
  simp only [List.map_cons,List.map_replicate,List.map_append,vertexOp_mul,h,matrixWord,
    matrixWord_append,physical_word]
  rw [physicalThree, show N-m = (N-m-1)+1 by omega, pow_succ' (physicalStep β b)]
  simp only [physicalStep,mul_assoc,Nat.add_sub_cancel]

theorem three_integral {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F : C(Point,ℂ)) (hm : 2 ≤ m) (hn : m < N) :
    (∫ X, A (cyclePolygon N X 0) * B (cyclePolygon N X 1) * F (cyclePolygon N X m) *
        vertexPhase N m a b north X ∂closedPathMeasure β hb N hs) =
      diagonalTrace (physicalThree N m β a b (vertexOp A) (vertexOp B) (vertexOp F)) := by
  simp_rw [← three_product a b A B F _ hm hn]
  rw [closedPathMeasure_product,closedWalk_trace β hb _ (by simpa),three_word _ _ _ _ _ _ hm hn]

theorem three_class {N m : ℕ} (β a b : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (A B F : C(Point,ℂ)) (hm : 2 ≤ m) (hn : m < N) :
    TraceClass (physicalThree N m β a b (vertexOp A) (vertexOp B) (vertexOp F)) := by
  rw [← three_word _ _ _ _ _ _ hm hn]
  apply matrixWord_class β hb
  simpa


/-- The half-phase convention for the physical step. -/
def symmetricStep (β a : ℝ) := phase a * fullStep β * phase a

/-- Change of phase convention across the two ends of an operator. -/
def rephase (a b : ℝ) (X : Op) : Op := phase (-a) * X * phase b

theorem rephase_mul (a b c : ℝ) (X Y : Op) :
    rephase a c (X * Y) = rephase a b X * rephase b c Y := by
  simp only [rephase,mul_assoc]
  rw [← mul_assoc (phase b),phase_cancel,one_mul]

theorem rephase_vertex (a b : ℝ) (X : C(Point,ℂ)) :
    rephase a b (vertexOp X) = phase (b-a) * vertexOp X := by
  rw [rephase,mul_assoc,vertexOp_phase,← mul_assoc,← phase_add,show -a+b=b-a by ring]

theorem rephase_step (β a : ℝ) :
    rephase a a (physicalStep β a) = symmetricStep β a := by
  rw [rephase,physicalStep,← mul_assoc,← phase_add,show -a+2*a=a by ring,symmetricStep]

theorem phase_zero : phase 0 = 1 := by
  simpa [← phase_add] using phase_cancel 0

theorem rephase_power (β a : ℝ) (n : ℕ) :
    rephase a a (physicalStep β a ^ n) = symmetricStep β a ^ n := by
  induction n with
  | zero => simp [rephase,← phase_add, phase_zero]
  | succ n ih => rw [pow_succ,rephase_mul a a,ih,rephase_step,pow_succ]

theorem three_gauge {N m : ℕ} (β a b : ℝ) (A B F : C(Point,ℂ)) :
    phase (-b) * physicalThree N m β a b (vertexOp A) (vertexOp B) (vertexOp F) * phase b =
      phase (a-b) * (vertexOp A * symmetricStep β a * vertexOp B * symmetricStep β a) *
        (symmetricStep β a ^ (m-2) * (phase (b-a) * vertexOp F * symmetricStep β b ^ (N-m))) := by
  change rephase b b (physicalThree N m β a b _ _ _) = _
  rw [physicalThree,rephase_mul b a,rephase_mul b a,rephase_vertex,rephase_step,
    rephase_mul a a,rephase_mul a a,rephase_vertex,sub_self,phase_zero,one_mul,rephase_step,
    rephase_mul a a,rephase_power,rephase_mul a b,rephase_vertex,rephase_power]
  simp only [mul_assoc]

theorem symmetric_parity (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    symmetricStep (Real.pi-δ) a = vertexForward δ a * parity := by
  rw [symmetricStep, vertexForward, fullStep_parity δ hd, mul_assoc _ (fullStep δ * parity),
    mul_assoc, parity_phase]
  simp only [mul_assoc]

theorem parity_symmetric (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    parity * symmetricStep (Real.pi-δ) a = vertexForward δ (-a) := by
  rw [symmetricStep, vertexForward, neg_neg, ← mul_assoc, ← mul_assoc, parity_phase,
    mul_assoc _ parity, parity_fullStep δ hd]

theorem symmetric_square (δ a : ℝ) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    symmetricStep (Real.pi-δ) a ^ 2 = pair δ a := by
  have hd' : 0 < δ ∧ δ < Real.pi := ⟨hd.1, by linarith [hd.2,Real.pi_pos]⟩
  rw [sq]
  conv_lhs => lhs; rw [symmetric_parity _ _ hd']
  rw [mul_assoc, parity_symmetric _ _ hd']
  simp only [vertexForward,neg_neg,fullStep_eq_step _ hd,pair]

theorem undo_rephase (a b : ℝ) (X : Op) :
    phase a * rephase a b X * phase (-b) = X := by
  rw [rephase,← mul_assoc,← mul_assoc,phase_cancel,one_mul,mul_assoc,phase_cancel,mul_one]

theorem physical_even (δ a : ℝ) (k : ℕ) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    physicalStep (Real.pi-δ) a ^ (2*k) = phase a * pair δ a ^ k * phase (-a) := by
  rw [← symmetric_square δ a hd,← pow_mul,← rephase_power,undo_rephase]

theorem physical_square (δ a : ℝ) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    physicalStep (Real.pi-δ) a ^ 2 = phase a * pair δ a * phase (-a) := by
  simpa using physical_even δ a 1 hd


theorem parity_involution : parity * parity = 1 := by
  apply matrix_ext
  intro i
  rw [mul_apply_eq_comp, parity_basis, map_smul, parity_basis, smul_smul, ← mul_pow]
  simp

theorem vertexOp_neg (F : C(Point,ℂ)) : vertexOp (-F) = -vertexOp F := by
  apply matrix_ext
  intro i
  rw [← fourier_mode]
  have h : -F * mode i = -(F * mode i) := by ext x; simp
  simp only [vertexOp,neg_apply,Weight.matrix_ofC,h,map_neg]

theorem parity_coord (e : Point) : parity * coordOp e = -(coordOp e * parity) := by
  have h : (Weight.ofC (coordFun e)).reflect = Weight.ofC (-coordFun e) := by
    unfold Weight.reflect Weight.ofC
    congr 1
    funext x
    simp [coordFun]
  have he := Weight.reflect_matrix (Weight.ofC (coordFun e))
  rw [h] at he
  change vertexOp (-coordFun e) = _ at he
  rw [vertexOp_neg] at he
  change -(coordOp e) = parity * coordOp e * parity at he
  rw [← neg_mul,he,mul_assoc,parity_involution,mul_one]

theorem phase_coord (a : ℝ) (e : Point) : phase a * coordOp e = coordOp e * phase a :=
  (vertexOp_phase (coordFun e) a).symm

theorem symmetric_increment (δ a : ℝ) (e : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    (coordOp e * symmetricStep (Real.pi-δ) a + symmetricStep (Real.pi-δ) a * coordOp e) *
      symmetricStep (Real.pi-δ) a = -(δ^2) • markedPair δ a e := by
  have hd' : 0 < δ ∧ δ < Real.pi := ⟨hd.1, by linarith [hd.2,Real.pi_pos]⟩
  have h : coordOp e * symmetricStep (Real.pi-δ) a + symmetricStep (Real.pi-δ) a * coordOp e =
      -(phase a * difference δ e * phase (-a)) * parity := by
    rw [symmetric_parity _ _ hd',mul_assoc _ parity,parity_coord,vertexForward,fullStep_eq_step _ hd,
      difference,mul_sub,sub_mul,neg_sub,sub_mul]
    simp only [mul_neg,sub_eq_add_neg,mul_assoc]
    rw [← mul_assoc (coordOp e) (phase a),← phase_coord,← mul_assoc (phase (-a)) (coordOp e),phase_coord (-a)]
    simp only [mul_assoc]
  rw [h,mul_assoc,parity_symmetric _ _ hd',vertexForward,neg_neg,fullStep_eq_step _ hd,
    markedPair,scaledDifference,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,neg_smul,
    smul_inv_smul₀ (by have := hd.1; positivity : δ^2 ≠ 0),neg_mul]

theorem physical_increment (δ a : ℝ) (e : Point) (hd : 0 < δ ∧ δ ≤ Real.pi/4) :
    (coordOp e * physicalStep (Real.pi-δ) a + physicalStep (Real.pi-δ) a * coordOp e) *
      physicalStep (Real.pi-δ) a = -(δ^2) • (phase a * markedPair δ a e * phase (-a)) := by
  have h : rephase a a (coordOp e) = coordOp e := by
    rw [rephase,phase_coord,mul_assoc,← phase_add,neg_add_cancel,phase_zero,mul_one]
  have hadd (X Y : Op) : rephase a a (X+Y) = rephase a a X + rephase a a Y := by
    rw [rephase,rephase,rephase,mul_add,add_mul]
  refine (undo_rephase a a _).symm.trans ?_
  rw [rephase_mul a a, hadd, rephase_mul a a, rephase_mul a a,
      rephase_step,h,symmetric_increment δ a e hd,mul_smul_comm,smul_mul_assoc]

end Pendulum.Spherical
