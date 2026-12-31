module

public import Spherical.Hairpin

/-!
# Path expectation and closure

The open path starts uniformly and takes N independent angular draws.
Its true last vertex enters the heat kernel. The midpoint observable
uses the cyclic list of its first N vertices, so the last midpoint
joins vertex N−1 to vertex 0.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame Filter Topology
open scoped RealInnerProductSpace

def pathCons (x : Point) (X : ℕ → Point) : ℕ → Point
  | 0 => x
  | k+1 => X k

/-- Successive angular integration, conditional on the starting point.
The path is held constant beyond the last step. -/
def pathIntegral (β : ℝ) : ℕ → Point → ((ℕ → Point) → ℂ) → ℂ
  | 0, x, F => F (fun _ => x)
  | n+1, x, F =>
    ∫ u, pathIntegral β n (neighbor x β u) (fun X => F (pathCons x X)) ∂direction

def pathExpectation (β : ℝ) (N : ℕ) (F : (ℕ → Point) → ℂ) : ℂ :=
  ∫ x, pathIntegral β N x F ∂uniform

/-- Projecting a path of the prescribed angles onto the physical radius
gives unit edges. -/
theorem polygon_unit_edge (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (x y : Point)
    (h : ⟪x.val, y.val⟫ = Real.cos β) :
    ‖polygonRadius β • x.val - polygonRadius β • y.val‖ = 1 := by
  have hs : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.1, hb.2])
  have hu : ‖x.val - y.val‖ = 2 * Real.sin (β / 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, h, point_norm, point_norm, cos_half_eq]
    ring
  rw [← smul_sub, norm_smul, hu, Real.norm_eq_abs, polygonRadius,
    abs_of_pos (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- An integral depends only on the values on admissible open paths. -/
theorem pathIntegral_congr (β : ℝ) (N : ℕ) (x : Point) {F G : (ℕ → Point) → ℂ}
    (h : ∀ X, X 0 = x → (∀ k < N, ⟪(X k).val, (X (k+1)).val⟫ = Real.cos β) → F X = G X) :
    pathIntegral β N x F = pathIntegral β N x G := by
  induction N generalizing x F G with
  | zero => exact h (fun _ => x) rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))
  | succ n ih =>
    rw [pathIntegral, pathIntegral]
    apply integral_congr_ae
    filter_upwards with u
    apply ih
    intro X hx hv
    apply h _ rfl
    intro k hk
    cases k with
    | zero =>
      change ⟪x.val, (X 0).val⟫ = Real.cos β
      rw [hx, neighbor_inner]
    | succ k => exact hv k (Nat.lt_of_succ_lt_succ hk)

theorem pathIntegral_const_mul (β : ℝ) (N : ℕ) (x : Point) (c : ℂ)
    (F : (ℕ → Point) → ℂ) :
    pathIntegral β N x (fun X => c * F X) = c * pathIntegral β N x F := by
  induction N generalizing x F with
  | zero => rfl
  | succ n ih =>
    rw [pathIntegral, pathIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    exact ih _ _

private theorem product_cons (L : List Weight) (x : Point) (X : ℕ → Point) (k : ℕ) :
    vertexProduct L (pathCons x X) (k+1) = vertexProduct L X k := by
  induction L generalizing k with
  | nil => rfl
  | cons w L ih => rw [vertexProduct, vertexProduct, pathCons, ih]

theorem pathIntegral_product (β : ℝ) (L : List Weight) (f : Point → ℂ) (x : Point) :
    pathIntegral β L.length x (fun X => vertexProduct L X 0 * f (X L.length)) =
      walkFun β L f x := by
  induction L generalizing x with
  | nil => simp [pathIntegral, vertexProduct, walkFun]
  | cons w L ih =>
    simp only [List.length_cons, pathIntegral, vertexProduct, pathCons,
      product_cons, mul_assoc, walkFun, avgFun]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [pathIntegral_const_mul, ih]

theorem walkIntegral_path (β : ℝ) (L : List Weight) (K : C(Point × Point, ℂ)) :
    walkIntegral β L K = pathExpectation β L.length
      (fun X => vertexProduct L X 0 * K (X 0, X L.length)) := by
  unfold walkIntegral pathExpectation
  apply integral_congr_ae
  filter_upwards with x
  rw [← pathIntegral_product]
  apply pathIntegral_congr
  intro X hx _
  rw [hx]

theorem closedWalk_path_limit (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    Tendsto (fun s => pathExpectation β L.length
      (fun X => vertexProduct L X 0 * returnKernel s (X 0, X L.length))) (𝓝[>] (0 : ℝ))
      (𝓝 (diagonalTrace (walkMatrix β L))) := by
  simp_rw [← walkIntegral_path]
  exact closedWalk_limit β hb L hn

/-- The cyclic polygon made from the open walk's first N directions. -/
def closePath (N : ℕ) (X : ℕ → Point) (k : ℕ) := X (k % N)

private theorem product_close (N : ℕ) (X : ℕ → Point) (L : List Weight) (k : ℕ)
    (hk : k + L.length ≤ N) :
    vertexProduct L (closePath N X) k = vertexProduct L X k := by
  induction L generalizing k with
  | nil => rfl
  | cons w L ih =>
    rw [List.length_cons] at hk
    rw [vertexProduct, vertexProduct, ih _ (by omega), closePath, Nat.mod_eq_of_lt (by omega)]

/-- The regularized expectation with the actual hairpin weight. -/
def midpointExpectation (N m : ℕ) (β h s : ℝ) : ℂ :=
  pathExpectation β N (fun X =>
    Complex.exp (Complex.I * ↑(h * N * midpointQ N m β (closePath N X))) *
      returnKernel s (X 0, X N))

theorem midpointExpectation_eq (N m : ℕ) (β h s : ℝ) (hm : 0 < m) (hn : m < N) :
    midpointExpectation N m β h s = walkIntegral β (midpointWeights N m β h) (returnKernel s) := by
  rw [walkIntegral_path, midpointWeights_length _ _ _ _ hm hn, midpointExpectation]
  congr 1
  funext X
  rw [← midpoint_product _ _ _ _ _ hm hn (by simp [closePath]), product_close]
  rw [midpointWeights_length _ _ _ _ hm hn, Nat.zero_add]

theorem midpointExpectation_limit (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    Tendsto (midpointExpectation N m β h) (𝓝[>] (0 : ℝ)) (𝓝 (midpointWalk N m β h)) := by
  have hl : 6 ≤ (midpointWeights N m β h).length := by
    rwa [midpointWeights_length _ _ _ _ hm hn]
  rw [midpointWalk, closedWalk_trace _ hb _ hl]
  exact (closedWalk_limit β hb _ hl).congr'
    (.of_forall fun s => (midpointExpectation_eq N m β h s hm hn).symm)

end Pendulum.Spherical
