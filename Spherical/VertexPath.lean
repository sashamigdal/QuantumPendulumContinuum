module

public import Spherical.Vertex
public import Spherical.Axis
public import Spherical.WalkMass

/-!
# Vertex hairpin and its heat-regularized trace

The vertex observable averages physical vertices of radius
1/(2 sin(β/2)). A mark belongs to the arc leaving it. The heat kernel
uses the open endpoint at step N, and the observable uses precisely the
first N vertices. Its value after integration is independent of the axis.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset
open scoped RealInnerProductSpace

def vertexQ (N m : ℕ) (β : ℝ) (X : ℕ → Point) : ℝ :=
  (∑ k ∈ range m, polygonRadius β * height (X k)) / m -
  (∑ k ∈ range (N-m), polygonRadius β * height (X (m+k))) / (↑(N-m) : ℝ)

def axisVertexHeight (β : ℝ) (e : Point) (X : ℕ → Point) (k : ℕ) : ℝ :=
  polygonRadius β * ⟪e.val, (X k).val⟫

def axisVertexQ (N m : ℕ) (β : ℝ) (e : Point) (X : ℕ → Point) : ℝ :=
  (∑ k ∈ range m, axisVertexHeight β e X k) / m -
  (∑ k ∈ range (N-m), axisVertexHeight β e X (m+k)) / (↑(N-m) : ℝ)

private theorem product_arc (b : ℝ) (n : ℕ) (X : ℕ → Point) (k : ℕ) :
    vertexProduct (List.replicate n (Weight.ofC (phaseFun (2*b)))) X k =
      Complex.exp (scale (2*b) * (↑(∑ j ∈ range n, height (X (k+j))) : ℂ)) := by
  induction n with
  | zero => simp [vertexProduct]
  | succ n ih =>
    rw [List.replicate_succ', vertexProduct_append, ih, List.length_replicate,
      vertexProduct, vertexProduct, mul_one, sum_range_succ, Complex.ofReal_add,
      mul_add, Complex.exp_add]
    exact congrArg (_ * ·) (phaseFun_apply _ (X (k+n)))

theorem vertex_phase (N m : ℕ) (β h : ℝ) (X : ℕ → Point) :
    h * N * vertexQ N m β X =
      coupling N m β h * (∑ k ∈ range m, height (X k)) +
      coupling N (N-m) β (-h) * (∑ k ∈ range (N-m), height (X (m+k))) := by
  rw [vertexQ, ← mul_sum, ← mul_sum, coupling, coupling, polygonRadius]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem vertex_product (N m : ℕ) (β h : ℝ) (X : ℕ → Point) :
    vertexProduct (vertexWeights N m β h) X 0 =
      Complex.exp (Complex.I * (↑(h * N * vertexQ N m β X) : ℂ)) := by
  simp only [vertexWeights, vertexFields, List.map_append, List.map_replicate,
    vertexProduct_append, List.length_replicate, product_arc, Nat.zero_add,
    vertex_phase, ← Complex.exp_add]
  congr 1
  unfold scale
  push_cast
  ring

def vertexExpectation (N m : ℕ) (β h s : ℝ) : ℂ :=
  pathExpectation β N (fun X =>
    Complex.exp (Complex.I * ↑(h * N * vertexQ N m β X)) *
      returnKernel s (X 0, X N))

def axisVertexExpectation (N m : ℕ) (β h s : ℝ) (e : Point) : ℂ :=
  pathExpectation β N (fun X =>
    Complex.exp (Complex.I * ↑(h * N * axisVertexQ N m β e X)) *
      returnKernel s (X 0, X N))

theorem vertexExpectation_axis (N m : ℕ) (β h s : ℝ) (e : Point) (hs : 0 < s) :
    axisVertexExpectation N m β h s e = vertexExpectation N m β h s := by
  let F (X : ℕ → Point) := Complex.exp (Complex.I * ↑(h * N * vertexQ N m β X)) *
    returnKernel s (X 0, X N)
  have hc : Continuous F := by
    unfold F vertexQ
    fun_prop
  change _ = pathExpectation β N F
  rw [← pathExpectation_act β N (frame e) hc.measurable, axisVertexExpectation]
  congr 1
  funext X
  simp only [F, returnKernel_act s hs, vertexQ, axisVertexQ, axisVertexHeight, height_frame]

theorem vertexExpectation_eq (N m : ℕ) (β h s : ℝ) (hm : m ≤ N) :
    vertexExpectation N m β h s = walkIntegral β (vertexWeights N m β h) (returnKernel s) := by
  rw [walkIntegral_path, vertexWeights_length _ _ _ _ hm, vertexExpectation]
  simp_rw [vertex_product]

theorem vertexExpectation_limit (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (hm : m ≤ N) :
    Tendsto (vertexExpectation N m β h) (𝓝[>] (0 : ℝ)) (𝓝 (vertexWalk N m β h)) := by
  have hl : 6 ≤ (vertexWeights N m β h).length := by
    rwa [vertexWeights_length _ _ _ _ hm]
  rw [vertexWalk, closedWalk_trace _ hb _ hl]
  exact (closedWalk_limit β hb _ hl).congr'
    (.of_forall fun s => (vertexExpectation_eq N m β h s hm).symm)

theorem axisVertexExpectation_limit (N m : ℕ) (β h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (_hm : 0 < m) (hn : m < N) :
    Tendsto (fun s => axisVertexExpectation N m β h s e) (𝓝[>] (0 : ℝ))
      (𝓝 (vertexWalk N m β h)) := by
  exact (vertexExpectation_limit N m β h hb hs hn.le).congr'
    (eventually_mem_nhdsWithin.mono fun s hpos =>
      (vertexExpectation_axis N m β h s e hpos).symm)

/-- The finite path integral of the vertex hairpin equals the trace
with the two endpoint phases, in any unit measuring direction. -/
theorem vertex_path_trace (N m : ℕ) (δ h : ℝ) (e : Point) (hd : 0 < δ ∧ δ < Real.pi)
    (he : Even N) (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (fun s => axisVertexExpectation N m (Real.pi-δ) h s e) (𝓝[>] (0 : ℝ))
      (𝓝 (vertexTrace N m δ (coupling N m (Real.pi-δ) h)
        (coupling N (N-m) (Real.pi-δ) (-h)))) := by
  rw [← vertexWalk_trace N m δ h hd he hs hm hn]
  exact axisVertexExpectation_limit N m _ h e (by constructor <;> linarith [hd.1,hd.2]) hs hm hn

theorem vertexWeights_zero (N m : ℕ) (β : ℝ) (hm : m ≤ N) :
    vertexWeights N m β 0 = List.replicate N (Weight.ofC 1) := by
  have hz : phaseFun 0 = 1 := by
    ext x : 1
    simp [phaseFun_apply, scale]
  simp only [vertexWeights, vertexFields, coupling, neg_zero, zero_mul, zero_div,
    mul_zero, List.map_replicate, hz, ← List.replicate_add, Nat.add_sub_of_le hm]

theorem vertexWalk_zero (N m : ℕ) (β : ℝ) (_hm : 0 < m) (hn : m < N) :
    vertexWalk N m β 0 = closedWalk β (List.replicate N (Weight.ofC 1)) := by
  rw [vertexWalk, vertexWeights_zero _ _ _ hn.le]

theorem vertexWalk_bound (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (_hm : 0 < m) (hn : m < N) :
    ‖vertexWalk N m β h‖ ≤ (closedWalk β (List.replicate N (Weight.ofC 1))).re := by
  have hl := vertexWeights_length N m β h hn.le
  have hunit (b : ℝ) : (Weight.ofC (phaseFun b)).supNorm = 1 := by
    have : Nonempty Point := ⟨north⟩
    change (⨆ x, ‖phaseFun b x‖) = _
    simp only [phaseFun_apply, Complex.norm_exp, scale]
    simp [Complex.div_ofNat_re]
  have hu : ((vertexWeights N m β h).map Weight.supNorm).prod = 1 := by
    simp [vertexWeights, vertexFields, hunit]
  have hw := closedWalk_bound β hb (vertexWeights N m β h) (by rwa [hl])
  rwa [hl, hu, one_mul] at hw

theorem vertexWalk_zero_ne (N m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) : vertexWalk N m β 0 ≠ 0 := by
  rw [vertexWalk_zero _ _ _ hm hn, ← midpointWalk_zero _ _ _ hm hn]
  exact midpointWalk_zero_ne N m β hb hs he hm hn

theorem vertexWalk_ratio_bound (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) :
    ‖vertexWalk N m β h / vertexWalk N m β 0‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (vertexWalk_zero_ne N m β hb hs he hm hn)),
    vertexWalk_zero _ _ _ hm hn, closedWalk_norm β hb N hs]
  exact vertexWalk_bound N m β h hb hs hm hn

/-- The remaining two steps with the source factors written in the
order of the odd-separation formula for Xᵛ in Lemma S38.3. -/
theorem vertexJoin_odd (m : ℕ) (δ a b : ℝ) (hm : Odd m) :
    vertexJoin m δ a b =
      phase (-a) * phase (2*a) * fullStep δ * phase (-2*b) * fullStep δ * phase b := by
  have h₁ : phase (-a) * phase (2*a) = phase a := by
    rw [← phase_add, show -a+2*a = a by ring]
  have h₂ : phase (-a) * phase (a-b) * phase (-b) = phase (-2*b) := by
    rw [← phase_add, ← phase_add, show -a+(a-b) + -b = -2*b by ring]
  simp only [vertexJoin, Nat.odd_iff.mp hm, one_ne_zero, decide_false, Bool.false_eq_true,
    ite_false, vertexForward, neg_neg, h₁, ← h₂, mul_assoc]

private theorem arc_correction (β : ℝ) (e : Point) (X : ℕ → Point) (j n : ℕ) :
    ∑ k ∈ range n, axisMidpointHeight β e X (j+k) =
      (∑ k ∈ range n, axisVertexHeight β e X (j+k)) +
      (axisVertexHeight β e X (j+n) - axisVertexHeight β e X j) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.add_succ]
    unfold axisMidpointHeight axisVertexHeight
    ring

/-- The finite endpoint correction hN(Q−Qᵛ) projected on an arbitrary
unit axis. Both observables use the same closed path. -/
theorem vertex_mark_correction (N m : ℕ) (β h : ℝ) (e : Point) (X : ℕ → Point)
    (hm : m ≤ N) (hc : X N = X 0) :
    h * N * axisMidpointQ N m β e X =
      h * N * axisVertexQ N m β e X + (coupling N m β h - coupling N (N-m) β (-h)) / 2 *
        (⟪e.val, (X m).val⟫ - ⟪e.val, (X 0).val⟫) := by
  have h₁ := arc_correction β e X 0 m
  simp only [Nat.zero_add] at h₁
  rw [axisMidpointQ, h₁, arc_correction, Nat.add_sub_of_le hm, axisVertexQ]
  simp only [axisVertexHeight, hc, polygonRadius, coupling, div_eq_mul_inv, mul_inv_rev]
  ring

end Pendulum.Spherical
