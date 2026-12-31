module

public import Spherical.Cyclic
public import Spherical.Trace
public import Spherical.Commutator

/-!
# The finite midpoint reduction

Each edge of an arc with field b receives a half-phase at both endpoints.
This gives the sum of the two half-phases at a mark. The antipodal
involution changes the sign of the phase and replaces the large step
π−δ by the small fullStep δ. On an odd-length arc the unpaired edge is taken
next to the other arc's unpaired edge.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open NormedSpace ContinuousLinearMap

local instance midpointRatOp : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  have hg : generator (a+b) = generator a + generator b := by
    simp only [generator, scale, Complex.ofReal_add, add_div, add_mul, add_smul]
  rw [phase, hg, exp_add_of_commute]
  · rfl
  · exact ((Commute.refl latitude).smul_left (scale a)).smul_right (scale b)

/-- The antipodal map on degree l acts by (−1)^l. -/
def parity : Op := diag (fun l => (-1)^l) (by simp)

theorem parity_apply (x : Modes) (i : ℕ) :
    parity x i = (-1:ℂ)^i.sqrt * x i := by
  simp [parity, diag_apply]

theorem parity_latitude : parity * latitude = -(latitude * parity) := by
  have hl : parity * lower = -(lower * parity) := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change parity (lower x) i = -lower (parity x) i
    rw [parity_apply, lower_apply, lower_apply, parity_apply, up_sqrt, pow_succ]
    ring
  have hr : parity * raise = -(raise * parity) := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change parity (raise x) i = -raise (parity x) i
    rw [parity_apply]
    by_cases h : ∃ k, up k = i
    · obtain ⟨k,rfl⟩ := h
      rw [raise_up, raise_up, parity_apply, up_sqrt, pow_succ]
      ring
    · rw [raise_edge _ _ h, raise_edge _ _ h, mul_zero, neg_zero]
  rw [latitude, mul_add, add_mul, hl, hr, neg_add]

theorem parity_phase (b : ℝ) : parity * phase b = phase (-b) * parity := by
  have h : SemiconjBy parity (generator b) (generator (-b)) := by
    rw [SemiconjBy, phase_neg, generator, mul_smul_comm, parity_latitude,
      neg_mul, smul_mul_assoc, smul_neg]
  exact h.exp_right

theorem p_reflect (l : ℕ) (δ : ℝ) : p l (Real.pi-δ) = (-1:ℝ)^l * p l δ := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more l h₀ h₁ =>
    apply mul_left_cancel₀ (show (l:ℝ)+2 ≠ 0 by positivity)
    rw [p_recur, Real.cos_pi_sub, h₀, h₁, pow_succ, pow_succ]
    linear_combination -(-1:ℝ)^l * p_recur l δ

private theorem reflect_range {δ : ℝ} (hd : 0 < δ ∧ δ < Real.pi) :
    0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by
  constructor <;> linarith [hd.1, hd.2]

theorem fullStep_parity (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    fullStep (Real.pi-δ) = fullStep δ * parity := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [fullStep_apply _ (reflect_range hd), p_reflect, mul_apply_eq_comp,
    fullStep_apply _ hd, parity_apply]
  push_cast
  ring

theorem parity_fullStep (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    parity * fullStep (Real.pi-δ) = fullStep δ := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [mul_apply_eq_comp, parity_apply, fullStep_apply _ (reflect_range hd),
    p_reflect, fullStep_apply _ hd]
  push_cast
  rw [← mul_assoc, ← mul_assoc, ← sq, pow_right_comm, neg_one_sq, one_pow, one_mul]

/-- In half-phase units the internal vertices carry twice the arc field
and the two marked vertices carry the sum of the fields. -/
def midpointFields (total mark : ℕ) (b₁ b₂ : ℝ) : List ℝ :=
  ((b₁+b₂) :: List.replicate (mark-1) (2*b₁)) ++
  ((b₁+b₂) :: List.replicate (total-mark-1) (2*b₂))

theorem midpointFields_length (total mark : ℕ) (b₁ b₂ : ℝ)
    (hm : 0 < mark) (hn : mark < total) :
    (midpointFields total mark b₁ b₂).length = total := by
  simp [midpointFields]
  omega

private def edgeStep (β b : ℝ) := phase b * fullStep β * phase b

private theorem edgeStep_pair (δ a b : ℝ) (hd : 0 < δ ∧ δ < Real.pi) :
    edgeStep (Real.pi-δ) a * edgeStep (Real.pi-δ) b =
      (phase a * fullStep δ * phase (-a)) * (phase (-b) * fullStep δ * phase b) := by
  have ha : edgeStep (Real.pi-δ) a = (phase a * fullStep δ * phase (-a)) * parity := by
    rw [edgeStep, fullStep_parity δ hd, mul_assoc _ (fullStep δ * parity), mul_assoc, parity_phase]
    simp only [mul_assoc]
  have hb : parity * edgeStep (Real.pi-δ) b = phase (-b) * fullStep δ * phase b := by
    rw [edgeStep, ← mul_assoc, ← mul_assoc, parity_phase, mul_assoc _ parity, parity_fullStep δ hd]
  rw [ha, mul_assoc, hb]

private theorem edgeStep_pow (β b : ℝ) (m : ℕ) (hm : 0 < m) :
    edgeStep β b ^ m =
      phase b * fullStep β * (phase (2*b) * fullStep β) ^ (m-1) * phase b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pow_succ, edgeStep, ← mul_assoc, mul_pow_mul, two_mul, phase_add]
  simp only [mul_assoc]

private theorem word_replicate (β : ℝ) (X : Op) (n : ℕ) :
    matrixWord β (List.replicate n X) = (X * fullStep β)^n := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih => rw [List.replicate_succ, matrixWord, ih, pow_succ']

private theorem midpoint_edges (β : ℝ) (N m : ℕ) (hm : 0 < m) (hn : m < N) (a b : ℝ) :
    phase (-b) * matrixWord β ((midpointFields N m a b).map phase) * phase b =
    edgeStep β a ^ m * edgeStep β b ^ (N-m) := by
  simp only [midpointFields, List.map_append, List.map_cons, List.map_replicate,
    matrixWord_append, matrixWord, word_replicate]
  rw [edgeStep_pow β a m hm, edgeStep_pow β b _ (by omega)]
  have he : phase (-b) * phase (a+b) = phase a := by
    rw [← phase_add, show -b+(a+b) = a by ring]
  simp only [← mul_assoc, he]
  simp only [phase_add a b, ← mul_assoc]

private theorem edgeStep_trace (δ a b : ℝ) (N m : ℕ) (hs : 6 ≤ N) (hm : 0 < m)
    (hn : m < N) (hd : 0 < δ ∧ δ < Real.pi) :
    diagonalTrace (matrixWord (Real.pi-δ) ((midpointFields N m a b).map phase)) =
      diagonalTrace (edgeStep (Real.pi-δ) a ^ m * edgeStep (Real.pi-δ) b ^ (N-m)) := by
  have hc := matrixWord_class _ (reflect_range hd) ((midpointFields N m a b).map phase)
    (by rw [List.length_map, midpointFields_length N m a b hm hn]; exact hs)
  rw [← midpoint_edges _ _ _ hm hn, mul_assoc (phase (-b)), (hc.right (phase b)).cyclic,
    mul_assoc, phase_cancel, mul_one]

private theorem regroup_edges (A B : Op) (N m : ℕ) (he : Even N) (hn : m < N) :
    A ^ m * B ^ (N-m) =
      (A*A)^(m/2) * ((if decide (m % 2 = 0) then 1 else A*B) * (B*B)^((N-m)/2)) := by
  have he' := Nat.even_iff.mp he
  by_cases h : m % 2 = 0
  · simp only [h, decide_true, ite_true, one_mul, ← sq, ← pow_mul]
    rw [show 2 * (m/2) = m by omega, show 2 * ((N-m)/2) = N-m by omega]
  · calc
      _ = A ^ (2*(m/2)+1) * B ^ (2*((N-m)/2)+1) := by
        rw [show 2*(m/2)+1 = m by omega, show 2*((N-m)/2)+1 = N-m by omega]
      _ = _ := by
        rw [pow_succ A, pow_succ' B, pow_mul, pow_mul]
        simp only [h, decide_false, Bool.false_eq_true, ite_false, sq, mul_assoc]

/-- Two closed arcs in slow coordinates, with one mixed pair precisely
when the marked vertices are an odd number of steps apart. -/
def pairedTrace (N m : ℕ) (δ a b : ℝ) : ℂ :=
  let pair := fun u v => (phase u * fullStep δ * phase (-u)) *
    (phase (-v) * fullStep δ * phase v)
  diagonalTrace (pair a a ^ (m/2) *
    ((if decide (m % 2 = 0) then 1 else pair a b) * pair b b ^ ((N-m)/2)))

theorem midpoint_trace_full (N m : ℕ) (δ a b : ℝ) (he : Even N)
    (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) (hd : 0 < δ ∧ δ < Real.pi) :
    diagonalTrace (matrixWord (Real.pi-δ) ((midpointFields N m a b).map phase)) =
      pairedTrace N m δ a b := by
  rw [edgeStep_trace _ _ _ _ _ hs hm hn hd, regroup_edges _ _ _ _ he hn]
  simp only [edgeStep_pair _ _ _ hd]
  rfl

/-- Exact reduction of the finite vertex phases to the two-arc trace.
The separation of the marks may be even or odd. -/
theorem midpoint_trace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) (he : Even (N n))
    (hs : 6 ≤ N n) (hm : 0 < m n) (hn : m n < N n) (hd : 0 < δ n ∧ δ n ≤ Real.pi/4) :
    diagonalTrace (matrixWord (Real.pi-δ n)
      ((midpointFields (N n) (m n) (field N m δ h n) (field N (N-m) δ (-h) n)).map phase)) =
    sphericalTrace N m δ h n := by
  have h : 0 < δ n ∧ δ n < Real.pi := ⟨hd.1, by linarith [hd.1, hd.2]⟩
  rw [midpoint_trace_full _ _ _ _ _ he hs hm hn h]
  simp only [pairedTrace, fullStep_eq_step _ hd]
  rfl

end Pendulum.Spherical
