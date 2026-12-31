module

public import Spherical.ShortArc
public import Spherical.SmallAngles
public import Spherical.PathProbability

/-!
# Second moment of a coordinate displacement on the closed walk

The coordinate difference across a marked arc is a commutator.
Its square can be inserted as one difference on each arc. Split
the longer commutator so that each term retains a free stretch for
smoothing. The two differences then supply the two powers of β
needed to cancel the squared physical radius.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.DisplacementTrace
open MeasureTheory Filter Topology
open scoped InnerProductSpace

def comm (A U : Op) := A * U - U * A

private theorem tr_sub {A B : Op} (ha : TraceClass A) (hb : TraceClass B) :
    diagonalTrace (A-B) = diagonalTrace A - diagonalTrace B := by
  unfold diagonalTrace
  rw [← ha.summable.tsum_sub hb.summable]
  exact tsum_congr fun i => inner_sub_right _ _ _

private theorem tr_four {A B C D : Op} (ha : TraceClass A) (hb : TraceClass B)
    (hc : TraceClass C) (hd : TraceClass D) :
    diagonalTrace ((A-B)-(C-D)) = (diagonalTrace A-diagonalTrace B) -
      (diagonalTrace C-diagonalTrace D) := by
  unfold diagonalTrace
  rw [← ha.summable.tsum_sub hb.summable,← hc.summable.tsum_sub hd.summable,
    ← (ha.summable.sub hb.summable).tsum_sub (hc.summable.sub hd.summable)]
  exact tsum_congr fun i => by simp [inner_sub_right]

private theorem tr_rotate {A B : Op} (ha : TraceClass A) (U : Op) :
    diagonalTrace (comm A U * comm U B) = diagonalTrace (comm B U * comm U A) := by
  rw [comm,sub_mul,tr_sub ((ha.right U).right _) ((ha.left U).right _),
    ← (ha.right U).cyclic,← (ha.left U).cyclic,
    ← tr_sub ((ha.right U).left _) ((ha.left U).left _),← mul_sub]
  change diagonalTrace (comm U B * (A * U - U * A)) = _
  rw [show A * U - U * A = -comm U A from (neg_sub _ _).symm,
    show comm U B = -comm B U from (neg_sub _ _).symm,neg_mul_neg]

private theorem tr_identity {A B : Op} (ht : TraceClass A ∨ TraceClass B) (U : Op) :
    diagonalTrace (comm A U * comm U B) =
      (diagonalTrace (A * U * U * B) - diagonalTrace (U * A * U * B)) -
      (diagonalTrace (U * A * U * B) - diagonalTrace (U * U * A * B)) := by
  have ht' (X Y Z : Op) : TraceClass (X*A*Y*B*Z) := by
    rcases ht with ha|hb
    · exact (((ha.left X).right Y).right B).right Z
    · exact (hb.left _).right Z
  have h₁ : TraceClass (A * U * (U * B)) := by simpa [mul_assoc] using ht' 1 (U*U) 1
  have h₂ : TraceClass (A * U * B) := by simpa using ht' 1 U 1
  have h₃ : TraceClass (U * A * B) := by simpa using ht' U 1 1
  have h₄ : TraceClass (U * A * (U * B)) := by simpa [mul_assoc] using ht' U U 1
  rw [comm,comm,sub_mul,mul_sub,mul_sub,← mul_assoc _ B,← mul_assoc (U*A) B,
    tr_four h₁ (h₂.right U) h₄ (h₃.right U),
    ← h₂.cyclic,← h₃.cyclic]
  simp only [mul_assoc]

private theorem free_class {β : ℝ} (hb : 0 < β ∧ β < Real.pi) {n : ℕ} (hn : 6 ≤ n) :
    TraceClass (fullStep β^n) := by
  have h := matrixWord_class β hb (List.replicate n (phase (2*0))) (by simpa)
  rw [physical_word,physicalStep,mul_zero,phase_zero,one_mul] at h
  exact h

private theorem free_comm {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (m : ℕ) (e : Point) : ‖comm (fullStep β^m) (coordOp e)‖ ≤ β * Real.sqrt m := by
  let L := List.replicate m (phaseFun (2*0))
  have hL : ∀ w ∈ L, ∀ x, ‖w x‖ ≤ 1 := by
    intro w hw x
    rw [(List.mem_replicate.mp hw).2]
    simp [phaseFun_apply,scale]
  have h := short_open_arc β hb L hL e
  have he : vertexOp (phaseFun (2*0)) = phase (2*0) := phase_matrix _
  rw [show L = _ from rfl,List.map_replicate,he,physical_word,physicalStep,mul_zero,
    phase_zero,one_mul,List.length_replicate] at h
  exact h


def cost := 8 + 3584/gap

theorem cost_pos : 0 < cost := by have := gap_pos; unfold cost; positivity

private theorem free_trace_bound {N n : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hn : 64 ≤ N) (hm : N ≤ 4*n+3)
    (X Y : Op) : ‖diagonalTrace (X * fullStep β^n * Y)‖ ≤
      ‖X‖ * ‖Y‖ * (cost * (closedPathMeasure β hb N hs).real Set.univ) := by
  let j := N/8
  let k := n-(j+j)
  have hj : 4 ≤ j := by unfold j; omega
  have hn' : (N:ℝ) ≤ 16*j := by exact_mod_cast (show N ≤ 16*j by unfold j; omega)
  have hβ := hb.1
  have hp := gap_pos
  have hlow := fullStep_trace_lower hb hs he
  rw [fullStep_trace_reflected hb hs he,← closedPathMeasure_trace _ hb _ hs,
    Complex.ofReal_re] at hlow
  let B := cost * (closedPathMeasure β hb N hs).real Set.univ
  have hB : 0 ≤ B := mul_nonneg cost_pos.le measureReal_nonneg
  have hscale : 2 + 56 / (j * (gap * β^2)) ≤ B := by
    have hN : 0 < N := by omega
    have hj' : 0 < j := by omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow cost_pos.le)
    have hr : 56 / (j * (gap * β^2)) ≤ 896/gap * (1/(N*β^2)) := by
      field_simp
      linarith only [hn']
    refine (add_le_add le_rfl hr).trans ?_
    calc
      _ ≤ (2 + 896/gap * (1/(N*β^2))) + (896/gap + 2*(1/(N*β^2))) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by unfold cost; ring
  obtain ⟨h₁,h₂⟩ := small_angle_smoothing hβ hu (norm_one.le : ‖(1:Op)‖ ≤ 1) hj
  rw [one_mul] at h₁ h₂
  have h₃ := h₂.trans (Real.sqrt_le_sqrt hscale)
  have hk := power_bound (fullStep_norm β) k
  have h₄ := (h₁.leftBound X).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  have h₅ := (h₁.rightBound (fullStep β^k * Y)).trans
    (mul_le_mul h₃ ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hk)) (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [show n = j+j+k by unfold j k; omega,pow_add,pow_add,← mul_assoc X,← mul_assoc X,
    mul_assoc (X * _),mul_assoc (X * fullStep β ^ j),mul_assoc (fullStep β ^ j)]
  refine ((h₁.left X).schwarz (h₁.right _)).trans ?_
  refine (mul_le_mul h₄ h₅ (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  change _ = ‖X‖ * ‖Y‖ * B
  linear_combination ‖X‖ * ‖Y‖ * Real.sq_sqrt hB

private theorem comm_bound {N m n : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hn : 64 ≤ N)
    (hm : N = m+n) (hl : m ≤ n) (e : Point) :
    ‖diagonalTrace (comm (fullStep β^m) (coordOp e) * comm (coordOp e) (fullStep β^n))‖ ≤
      2*cost*(β^2*N)*(closedPathMeasure β hb N hs).real Set.univ := by
  let a := n/2
  let b := n-a
  let X := comm (fullStep β^m) (coordOp e)
  let T := fullStep β
  let U := coordOp e
  have hβ := hb.1
  have hp := cost_pos
  have ha : TraceClass (T^a) := free_class hb (by unfold a; omega)
  have hbb : TraceClass (T^b) := free_class hb (by unfold b a; omega)
  have h₁ (k : ℕ) (hk : k ≤ N) : ‖comm (T^k) U‖ ≤ β * Real.sqrt N :=
    (free_comm hb k e).trans (by gcongr)
  have h₂ (k : ℕ) (hk : k ≤ N) : ‖comm U (T^k)‖ ≤ β * Real.sqrt N := by
    rw [comm,norm_sub_rev]
    exact h₁ k hk
  have hX : ‖X‖ ≤ β * Real.sqrt N := h₁ m (by omega)
  have heq : X * comm U (T^n) = X * T^a * comm U (T^b) +
      X * comm U (T^a) * T^b * 1 := by
    rw [show n = a+b by unfold a b; omega,pow_add]
    unfold comm
    noncomm_ring
  have htr : TraceClass (X * T^a * comm U (T^b)) := (ha.left X).right _
  have htr' : TraceClass (X * comm U (T^a) * T^b * 1) := (hbb.left _).right _
  have htrace : diagonalTrace (X * comm U (T^n)) = diagonalTrace (X * T^a * comm U (T^b)) +
      diagonalTrace (X * comm U (T^a) * T^b * 1) := by
    rw [heq]
    unfold diagonalTrace
    rw [← htr.summable.tsum_add htr'.summable]
    exact tsum_congr fun i => inner_add_right _ _ _
  rw [htrace]
  refine (norm_add_le _ _).trans ?_
  have hx := free_trace_bound (n := a) hb hu hs he hn (by unfold a; omega) X (comm U (T^b))
  have hy := free_trace_bound (n := b) hb hu hs he hn (by unfold b a; omega)
    (X * comm U (T^a)) 1
  rw [norm_one,mul_one ‖X * comm U (T^a)‖] at hy
  have hx' := mul_le_mul hX (h₂ b (by unfold b; omega)) (norm_nonneg _) (by positivity)
  have hy' := (norm_mul_le _ _).trans (mul_le_mul hX (h₂ a (by unfold a; omega))
    (norm_nonneg _) (by positivity))
  refine (add_le_add (hx.trans (mul_le_mul_of_nonneg_right hx' (by positivity)))
    (hy.trans (mul_le_mul_of_nonneg_right hy' (by positivity)))).trans_eq ?_
  linear_combination 2*cost*β^2*(closedPathMeasure β hb N hs).real Set.univ *
    Real.sq_sqrt (Nat.cast_nonneg N)


private theorem two_marks {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) (F G : C(Point,ℂ)) :
    (∫ X, F (cyclePolygon N X 0) * G (cyclePolygon N X m) ∂closedPathMeasure β hb N hs) =
      diagonalTrace (vertexOp F * fullStep β ^ m * vertexOp G * fullStep β ^ (N-m)) := by
  have h := three_integral β 0 0 hb hs F 1 G hm hn
  have hv (X : Polygon N) : vertexPhase N m 0 0 north X = 1 := by simp [vertexPhase]
  simp only [one_apply,mul_one,hv] at h
  rw [h,physicalThree,show vertexOp 1 = 1 from Weight.matrix_one,physicalStep,
    mul_zero,phase_zero,one_mul,one_mul]
  have hp : fullStep β ^ m = fullStep β * (fullStep β * fullStep β ^ (m-2)) := by
    rw [← pow_succ',← pow_succ',show m-2+1+1=m by omega]
  rw [hp]
  simp only [mul_assoc]

theorem displacement_bound {N m : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hu : β ≤ Real.pi/4) (hs : 6 ≤ N) (he : Even N) (hN : 64 ≤ N)
    (hm : 2 ≤ m) (hn : m < N) (e : Point) :
    (∫ X, (inner ℝ e.val ((cyclePolygon N X m).val - (cyclePolygon N X 0).val))^2
      ∂closedPathProbability β hb N hs he) ≤ 2*cost*(β^2*N) := by
  let n := N-m
  let F := coordFun e
  let U := coordOp e
  let μ := closedPathMeasure β hb N hs
  let A := fullStep β^m
  let B := fullStep β^n
  have ht : TraceClass A ∨ TraceClass B := by
    rcases le_total m n with h|h
    · exact .inr (free_class hb (by unfold n at *; omega))
    · exact .inl (free_class hb (by unfold n at *; omega))
  have hi (G H : C(Point,ℂ)) :
      Integrable (fun X => G (cyclePolygon N X 0) * H (cyclePolygon N X m)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have heq : (∫ X, (↑((inner ℝ e.val ((cyclePolygon N X m).val -
      (cyclePolygon N X 0).val))^2):ℂ) ∂μ) = diagonalTrace (comm A U * comm U B) := by
    rw [tr_identity ht]
    have h₁ := two_marks hb hs hm hn 1 (F*F)
    have h₂ := two_marks hb hs hm hn F F
    have h₃ := two_marks hb hs hm hn (F*F) 1
    rw [show vertexOp 1 = 1 from Weight.matrix_one,vertexOp_mul,one_mul,← mul_assoc] at h₁
    rw [show vertexOp 1 = 1 from Weight.matrix_one,vertexOp_mul,mul_one] at h₃
    have hU : vertexOp F = U := rfl
    rw [hU] at h₁ h₂ h₃
    rw [← h₁,← h₂,← h₃,← integral_sub (hi 1 (F*F)) (hi F F),
      ← integral_sub (hi F F) (hi (F*F) 1),← integral_sub ((hi 1 (F*F)).sub' (hi F F))
      ((hi F F).sub' (hi (F*F) 1))]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [one_apply,mul_apply,F,coordFun,ContinuousMap.coe_mk,inner_sub_right,
      Complex.ofReal_pow,Complex.ofReal_sub]
    ring
  have hbnd : ‖diagonalTrace (comm A U * comm U B)‖ ≤ 2*cost*(β^2*N)*μ.real Set.univ := by
    rcases le_total m n with h | h
    · exact comm_bound hb hu hs he hN (by unfold n; omega) h e
    · rw [tr_rotate (free_class hb (show 6 ≤ m by unfold n at *; omega))]
      exact comm_bound hb hu hs he hN (by unfold n; omega) h e
  let f (X : Polygon N) := (inner ℝ e.val ((cyclePolygon N X m).val -
    (cyclePolygon N X 0).val))^2
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← integral_complex_ofReal,
    closedPathProbability_integral,norm_div,← closedPathMeasure_mass β hb N hs,Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg,div_le_iff₀
      (zero_lt_one.trans_le (closedPathMeasure_ge_one β hb N hs he)),heq]
  exact hbnd

end Pendulum.Spherical.DisplacementTrace
