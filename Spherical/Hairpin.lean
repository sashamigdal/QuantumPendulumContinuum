module

public import Spherical.Geometric

/-!
# The midpoint observable on a closed polygon

The chosen direction is the first coordinate axis. For each edge the
projected midpoint is the mean of the two endpoint heights, multiplied
by the polygon radius. The difference of its two arc means is the
projection of the hairpin in Eq. (S-s2-Q).
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset

/-- The radius for unit edges subtending the angle β. -/
def polygonRadius (β : ℝ) : ℝ := 1 / (2 * Real.sin (β / 2))

def midpointHeight (β : ℝ) (X : ℕ → Point) (k : ℕ) : ℝ :=
  polygonRadius β * (height (X k) + height (X (k+1))) / 2

/-- The component of the midpoint hairpin along the first coordinate axis. -/
def midpointQ (N m : ℕ) (β : ℝ) (X : ℕ → Point) : ℝ :=
  (∑ k ∈ range m, midpointHeight β X k) / m -
    (∑ k ∈ range (N-m), midpointHeight β X (m+k)) / (↑(N-m) : ℝ)

/-- Multiply the weights at successive vertices of a path starting at index k. -/
def vertexProduct : List Weight → (ℕ → Point) → ℕ → ℂ
  | [], _, _ => 1
  | w :: L, X, k => w (X k) * vertexProduct L X (k+1)

theorem vertexProduct_append (L M : List Weight) (X : ℕ → Point) (k : ℕ) :
    vertexProduct (L ++ M) X k = vertexProduct L X k * vertexProduct M X (k + L.length) := by
  induction L generalizing k with
  | nil => simp [vertexProduct]
  | cons w L ih =>
    simp only [List.cons_append, vertexProduct, ih, List.length_cons, mul_assoc]
    rw [show k + 1 + L.length = k + (L.length + 1) by omega]

private theorem replicated_phase (b : ℝ) (n : ℕ) (X : ℕ → Point) (k : ℕ) :
    vertexProduct (List.replicate n (Weight.ofC (phaseFun b))) X k =
      Complex.exp (scale b * (↑(∑ j ∈ range n, height (X (k+j))) : ℂ)) := by
  induction n with
  | zero => simp [vertexProduct]
  | succ n ih =>
    rw [List.replicate_succ', vertexProduct_append, ih, List.length_replicate,
      vertexProduct, vertexProduct, mul_one, sum_range_succ, Complex.ofReal_add,
      mul_add, Complex.exp_add]
    exact congrArg (_ * ·) (phaseFun_apply b (X (k+n)))

private def interior (X : ℕ → Point) (k n : ℕ) : ℝ :=
  ∑ j ∈ range (n-1), height (X (k+1+j))

private def arcProjection (X : ℕ → Point) (k n : ℕ) : ℝ :=
  (height (X k) + height (X (k+n))) / 2 + interior X k n

private theorem midpoint_sum (β : ℝ) (X : ℕ → Point) (k n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range n, midpointHeight β X (k+j) = polygonRadius β * arcProjection X k n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold midpointHeight arcProjection interior
  rw [← sum_div, ← mul_sum, sum_add_distrib, sum_range_succ' (fun j => height (X (k+j))),
    sum_range_succ (fun j => height (X (k+j+1))), Nat.succ_sub_one]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one]
  ring

private theorem midpoint_phase (N m : ℕ) (β h : ℝ) (X : ℕ → Point)
    (hm : 0 < m) (hn : m < N) :
    h * N * midpointQ N m β X = coupling N m β h * arcProjection X 0 m +
      coupling N (N-m) β (-h) * arcProjection X m (N-m) := by
  have h₁ := midpoint_sum β X 0 m hm
  simp only [Nat.zero_add] at h₁
  rw [midpointQ, h₁, midpoint_sum β X m (N-m) (by omega), coupling, coupling, polygonRadius]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem fields_product (N m : ℕ) (a b : ℝ) (X : ℕ → Point)
    (hm : 0 < m) (hc : X N = X 0) (hn : m ≤ N) :
    vertexProduct ((midpointFields N m a b).map (fun t => Weight.ofC (phaseFun t))) X 0 =
      Complex.exp (Complex.I * (↑(a * arcProjection X 0 m + b * arcProjection X m (N-m)) : ℂ)) := by
  simp only [midpointFields, List.map_append, List.map_cons, List.map_replicate,
    vertexProduct_append, List.length_cons, List.length_replicate, Nat.zero_add,
    show m - 1 + 1 = m by omega, vertexProduct, replicated_phase]
  change phaseFun (a+b) (X 0) * Complex.exp (scale (2*a) * (interior X 0 m : ℂ)) *
    (phaseFun (a+b) (X m) * Complex.exp (scale (2*b) * (interior X m (N-m) : ℂ))) = _
  rw [phaseFun_apply, phaseFun_apply, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [arcProjection, Nat.zero_add, Nat.add_sub_of_le hn, hc, scale]
  push_cast
  ring

/-- On a closed path the marked and interior vertex factors are exactly
the exponential of the projected difference of midpoint means. -/
theorem midpoint_product (N m : ℕ) (β h : ℝ) (X : ℕ → Point)
    (hm : 0 < m) (hn : m < N) (hc : X N = X 0) :
    vertexProduct (midpointWeights N m β h) X 0 =
      Complex.exp (Complex.I * (↑(h * N * midpointQ N m β X) : ℂ)) := by
  rw [midpointWeights, fields_product _ _ _ _ _ hm hc hn.le, midpoint_phase _ _ _ _ _ hm hn]

end Pendulum.Spherical
