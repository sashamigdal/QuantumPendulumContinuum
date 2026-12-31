module

public import Continuum

/-!
# A scalar witness for the hypotheses of Pendulum.continuum_limit

On the one-dimensional complex space the Hilbert–Schmidt norm is the
operator norm, the trace of a product is the product of the two scalars,
and one vector spans the entire space. Both parities of m occur. This
checks consistency of the abstract data only.
-/

public section
noncomputable section
namespace ScalarWitness
open Filter Topology Pendulum

abbrev Op := ℂ →L[ℂ] ℂ

lemma eval_bound (A : Op) : ‖A 1‖ ≤ ‖A‖ := by
  simpa using A.le_opNorm 1

lemma op_bound (A : Op) : ‖A‖ ≤ ‖A 1‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have h : z • A 1 = A z := by rw [← map_smul]; simp
  calc
    ‖A z‖ = ‖z • A 1‖ := congrArg norm h.symm
    _ ≤ ‖A 1‖ * ‖z‖ := by rw [norm_smul, mul_comm]

/-- Scalar trace and Hilbert–Schmidt data. A single column suffices at every cutoff. -/
def H : Calculus ℂ where
  S _ := True
  size A := ‖A‖
  e _ := 1
  Q _ := 0
  count _ := 1
  form A B := A 1 * B 1
  pos A := norm_nonneg A
  cut L := by simp
  closedSub _ _ := trivial
  left _ _ := trivial
  right _ _ := trivial
  leftBound _ X := norm_mul_le X _
  rightBound _ X := norm_mul_le _ X
  split {A B} _ _ L := by simpa using op_bound (A - B)
  vanish _ := by simp
  subL _ _ _ := by simp [sub_mul]
  subR _ _ _ := by simp [mul_sub]
  schwarz {A B} _ _ := by
    rw [norm_mul]
    exact mul_le_mul (eval_bound A) (eval_bound B) (norm_nonneg _) (norm_nonneg _)

def N (n : ℕ) := 2 * (n+1)
def m (n : ℕ) := n+1
def δ (n : ℕ) := 1 / Real.sqrt (N n)
def h (_ : ℕ) := (1 : ℝ)
def T (_ : ℕ) : Op := 1
def K (_ _ : ℝ) : Op := 1

def G : Gauge ℂ where
  U := T
  V := T
  outer := Eventually.of_forall fun _ => le_of_eq norm_one
  inner := Eventually.of_forall fun _ => le_of_eq norm_one
  inverse := Eventually.of_forall fun _ _ => rfl
  limit x := ⟨x, tendsto_const_nhds⟩

theorem hN : Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  unfold N
  omega

theorem hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 (1/2)) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simp only [m, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hp : (0 : ℝ) < n + 1 := by positivity
  field_simp

theorem hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have hp : (0 : ℝ) < N n := by unfold N; positivity
  change 1 = Real.sqrt (N n) * δ n
  rw [δ, mul_one_div, div_self (Real.sqrt_pos_of_pos hp).ne']

theorem hd : Tendsto δ atTop (𝓝 0) :=
  (arc_scaling hN (by norm_num : (0 : ℝ) < 1/2) zero_lt_one hm hs).1

/-- Both paired operators are the identity. The tail projection is zero. -/
def data (P : ℕ → Op) (hp : ∀ n, P n = 1)
    (r : ℕ → ℕ) (b : ℕ → ℝ) (t b₀ : ℝ) :
    Estimates H K P (freePair T) r δ b t b₀ where
  c := 0
  g := 1
  M := 1
  hc := le_rfl
  hg := zero_lt_one
  hM := zero_le_one
  pair := by
    apply Eventually.of_forall
    intro n
    simp [hp, freePair, T]
  free := by
    intro L _
    have hl : Tendsto (fun n => (L:ℝ)^2 * (δ n)^2) atTop (𝓝 0) := by
      simpa using (hd.pow 2).const_mul ((L:ℝ)^2)
    filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine ⟨0, le_rfl, by rw [one_mul]; exact sub_nonneg.mpr hn.le, ?_⟩
    intro k
    simpa only [H, mul_zero, norm_zero] using (pow_nonneg (le_refl (0:ℝ)) k)
  smoothing := by
    apply Eventually.of_forall
    intro n j _
    exact ⟨trivial, by simp [H, hp]⟩
  heat := trivial
  initial _ := rfl
  continuous _ := continuousAt_const
  localError := by
    intro i
    refine ⟨0, le_rfl, Eventually.of_forall fun n j _ => ?_⟩
    simp [hp, K]

theorem gauged (n : ℕ) : gaugedPair T G.U G.V n = 1 := by simp [gaugedPair, G, T]

theorem free (n : ℕ) : freePair T n = 1 := by simp [freePair, T]

theorem heat (b : ℝ) : heatTrace H K (1/2) 1 b = 1 := by simp [heatTrace, H, K]

/-- Apply the two-arc theorem with alternating separation parity and unit traces. -/
theorem witness :
    Tendsto (midpointTrace H N m T G G) atTop (𝓝 1) ∧
    Tendsto (freeTrace H N m T) atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, freeTrace H N m T n ≠ 0) ∧
    Tendsto (fun n => midpointTrace H N m T G G n / freeTrace H N m T n)
      atTop (𝓝 1) := by
  have he : ∀ᶠ n in atTop, Even (N n) := by
    exact Eventually.of_forall fun n => ⟨n+1, two_mul (n+1)⟩
  have hle : ∀ᶠ n in atTop, m n ≤ N n := by
    apply Eventually.of_forall
    intro n
    unfold N m
    omega
  have h0 : heatTrace H K (1/2) 1 0 ≠ 0 := by rw [heat]; exact one_ne_zero
  have ht : Mark T := identity_mark
  have hh : Tendsto h atTop (𝓝 1) := tendsto_const_nhds
  have w := continuum_limit hN he hle (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    zero_lt_one hm hs hh ht G G (data _ gauged _ _ _ _) (data _ gauged _ _ _ _)
    (data _ free _ _ _ _) (data _ free _ _ _ _) h0
  simpa only [heat, div_one] using w

end ScalarWitness
end
