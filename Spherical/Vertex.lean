module

public import Spherical.Geometric

/-!
# The finite vertex observable

Every vertex belongs to the arc which starts with its outgoing edge.
Changing gauge on the two arcs then leaves a phase at each mark.
For an odd separation there is an unpaired step on either side of
the second mark and the antipodal change of coordinates reverses
its phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

/-- Twice the field is used because `phaseFun` carries a half phase. -/
def vertexFields (N m : ℕ) (a b : ℝ) : List ℝ :=
  List.replicate m (2*a) ++ List.replicate (N-m) (2*b)

def vertexWeights (N m : ℕ) (β h : ℝ) : List Weight :=
  (vertexFields N m (coupling N m β h) (coupling N (N-m) β (-h))).map
    (fun t => Weight.ofC (phaseFun t))

def vertexWalk (N m : ℕ) (β h : ℝ) : ℂ := closedWalk β (vertexWeights N m β h)

theorem vertexWeights_length (N m : ℕ) (β h : ℝ) (hm : m ≤ N) :
    (vertexWeights N m β h).length = N := by
  simp [vertexWeights, vertexFields, Nat.add_sub_of_le hm]

def vertexForward (δ a : ℝ) : Op := phase a * fullStep δ * phase (-a)

def vertexPair (δ a : ℝ) : Op := vertexForward δ a * vertexForward δ (-a)

/-- The central phase has exponent ±i(a-b)z/2 at polar height z.
The two extra steps occur precisely when the mark is odd. -/
def vertexJoin (m : ℕ) (δ a b : ℝ) : Op :=
  if decide (m%2=0) then phase (b-a)
  else vertexForward δ a * phase (a-b) * vertexForward δ (-b)

/-- For odd m the second power counts only the complete pairs in the
second arc, giving r₂−1 in the convention N−m = 2r₂−1. -/
def vertexTrace (N m : ℕ) (δ a b : ℝ) : ℂ :=
  diagonalTrace (vertexPair δ a ^ (m/2) *
    (vertexJoin m δ a b * (vertexPair δ b ^ ((N-m)/2) * phase (a-b))))

private def gaugedStep (β a : ℝ) : Op := phase a * fullStep β * phase a

private theorem gauge_arc (β a : ℝ) (n : ℕ) :
    phase (-a) * (phase (2*a) * fullStep β)^n = gaugedStep β a ^ n * phase (-a) := by
  have hc : phase (-a) * phase a = 1 := by simpa using phase_cancel (-a)
  have hs : phase (-a) * (phase (2*a) * fullStep β) = gaugedStep β a * phase (-a) := by
    rw [← mul_assoc, two_mul, phase_add, ← mul_assoc, hc, one_mul, gaugedStep,
      mul_assoc _ (phase a) (phase (-a)), phase_cancel, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hs, ← mul_assoc, ← pow_succ]

private theorem phase_sub (a b : ℝ) : phase (-a) * phase b = phase (b-a) := by
  rw [← phase_add, sub_eq_add_neg, add_comm]

private theorem vertex_word (β : ℝ) (a : ℝ) (n : ℕ) :
    matrixWord β (List.replicate n (phase (2*a))) = (phase (2*a) * fullStep β)^n := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih => rw [List.replicate_succ, matrixWord, ih, pow_succ']

private theorem gauge_word (N m : ℕ) (β a b : ℝ) :
    phase (-a) * matrixWord β ((vertexFields N m a b).map phase) * phase a =
    gaugedStep β a ^ m *
      (phase (b-a) * (gaugedStep β b ^ (N-m) * phase (a-b))) := by
  rw [vertexFields, List.map_append, List.map_replicate, List.map_replicate, matrixWord_append,
    vertex_word, vertex_word, ← mul_assoc, gauge_arc]
  have he : phase (-a) = phase (b-a) * phase (-b) := by
    rw [← phase_add, show b-a + -b = -a by ring]
  rw [he]
  simp only [mul_assoc]
  rw [← mul_assoc (phase (-b)), gauge_arc, mul_assoc, phase_sub]

private theorem gauged_parity (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    gaugedStep (Real.pi-δ) a = vertexForward δ a * parity := by
  rw [gaugedStep, vertexForward, fullStep_parity δ hd, mul_assoc _ (fullStep δ * parity),
    mul_assoc, parity_phase]
  simp only [mul_assoc]

private theorem parity_gauged (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    parity * gaugedStep (Real.pi-δ) a = vertexForward δ (-a) := by
  rw [gaugedStep, vertexForward, neg_neg, ← mul_assoc, ← mul_assoc, parity_phase,
    mul_assoc _ parity, parity_fullStep δ hd]

private theorem gauged_square (δ a : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    gaugedStep (Real.pi-δ) a ^ 2 = vertexPair δ a := by
  rw [sq, vertexPair]
  conv_lhs => lhs; rw [gauged_parity _ _ hd]
  rw [mul_assoc, parity_gauged _ _ hd]

private theorem gauged_join (δ a b : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    gaugedStep (Real.pi-δ) a * phase (b-a) * gaugedStep (Real.pi-δ) b =
      vertexForward δ a * phase (a-b) * vertexForward δ (-b) := by
  rw [gauged_parity δ a hd, mul_assoc _ parity, parity_phase, neg_sub, ← mul_assoc,
    mul_assoc, parity_gauged _ _ hd]

private theorem split_arcs (N m : ℕ) (δ a b : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hm : m ≤ N) :
    gaugedStep (Real.pi-δ) a ^ m *
      (phase (b-a) * (gaugedStep (Real.pi-δ) b ^ (N-m) * phase (a-b))) =
      vertexPair δ a ^ (m/2) *
        (vertexJoin m δ a b * (vertexPair δ b ^ ((N-m)/2) * phase (a-b))) := by
  have he' := Nat.even_iff.mp he
  by_cases h : m % 2 = 0
  · rw [vertexJoin, ite_eq_left (by simp [h]), ← gauged_square δ a hd, ← gauged_square δ b hd,
      ← pow_mul, ← pow_mul, show 2*(m/2)=m by omega, show 2*((N-m)/2)=N-m by omega]
  · have hodd (k : ℕ) (hk : k%2 = 1) (X : Op) : X^k = (X^2)^(k/2) * X := by
      rw [← pow_mul, ← pow_succ, show 2*(k/2)+1=k by omega]
    have hodd' (k : ℕ) (hk : k%2 = 1) (X : Op) : X^k = X * (X^2)^(k/2) := by
      rw [← pow_mul, ← pow_succ', show 2*(k/2)+1=k by omega]
    rw [hodd m (by omega), hodd' (N-m) (by omega), gauged_square δ a hd,
      gauged_square δ b hd, vertexJoin, ite_eq_right (by simp [h]), ← gauged_join δ a b hd]
    simp only [mul_assoc]

theorem vertex_fields_trace (N m : ℕ) (δ a b : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : m ≤ N) :
    diagonalTrace (matrixWord (Real.pi-δ) ((vertexFields N m a b).map phase)) =
      vertexTrace N m δ a b := by
  have hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]
  have hc := matrixWord_class _ hp ((vertexFields N m a b).map phase)
    (by simpa [vertexFields, Nat.add_sub_of_le hm])
  rw [vertexTrace, ← split_arcs N m δ a b hd he hm, ← gauge_word,
    mul_assoc (phase (-a)), (hc.right (phase a)).cyclic, mul_assoc, phase_cancel, mul_one]

/-- The two finite vertex formulas of Lemma S38.3 in a common notation. -/
theorem vertexWalk_trace (N m : ℕ) (δ h : ℝ) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (_hm : 0 < m) (hn : m < N) :
    vertexWalk N m (Real.pi-δ) h =
      vertexTrace N m δ (coupling N m (Real.pi-δ) h) (coupling N (N-m) (Real.pi-δ) (-h)) := by
  have hp : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1,hd.2]
  rw [vertexWalk, closedWalk_trace _ hp _ (by rwa [vertexWeights_length _ _ _ _ hn.le]),
    walkMatrix, vertexWeights, List.map_map]
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase := funext phase_matrix
  rw [e, vertex_fields_trace _ _ _ _ _ hd he hs hn.le]

end Pendulum.Spherical
