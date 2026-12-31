module

public import Spherical.ClosedWalk
public import Spherical.HeatPositive

/-!
# Bounds for weighted closed walks

For positive return time the heat kernel is a nonnegative integrand.
The triangle inequality at each angular average bounds the weighted
integral by the unweighted return mass times the product of the pointwise
supremum norms. The same inequality holds in the zero-time limit.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology TangentFrame

/-- A pointwise supremum norm for the actual Borel representative used by the walk. -/
def Weight.supNorm (w : Weight) : ℝ := ⨆ x : Point, ‖w x‖

theorem Weight.norm_le_supNorm (w : Weight) (x : Point) : ‖w x‖ ≤ w.supNorm := by
  apply le_ciSup _ x
  obtain ⟨M,hM⟩ := w.bounded
  exact ⟨M, by rintro _ ⟨y,rfl⟩; exact hM y⟩

theorem Weight.supNorm_nonneg (w : Weight) : 0 ≤ w.supNorm :=
  (norm_nonneg _).trans (w.norm_le_supNorm north)

theorem Weight.supNorm_ofC (f : C(Point,ℂ)) : (Weight.ofC f).supNorm = ‖f‖ :=
  (ContinuousMap.norm_eq_iSup_norm f).symm

@[simp] theorem Weight.supNorm_one : (Weight.ofC 1).supNorm = 1 := by
  have : Nonempty Point := ⟨north⟩
  change (⨆ _x : Point, ‖(1:ℂ)‖) = _
  simp

private theorem walkFun_dom (β : ℝ) (L : List Weight) (f : C(Point,ℂ))
    (hf : ∀ z, ‖f z‖ = (f z).re) (x : Point) :
    ‖walkFun β L f x‖ ≤ (L.map Weight.supNorm).prod *
      (walkFun β (List.replicate L.length (Weight.ofC 1)) f x).re := by
  induction L generalizing x with
  | nil => simpa [walkFun] using (hf x).le
  | cons w L ih =>
    let R := List.replicate L.length (Weight.ofC 1)
    let a := (L.map Weight.supNorm).prod
    have hR := walk_integrable β R f.continuous.measurable f.norm_coe_le_norm x
    have hb : ‖avgFun β (walkFun β L f) x‖ ≤ a * (avgFun β (walkFun β R f) x).re := by
      change ‖∫ u, walkFun β L f (neighbor x β u) ∂direction‖ ≤
        a * RCLike.re (∫ u, walkFun β R f (neighbor x β u) ∂direction)
      rw [← integral_re hR, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (hR.re.const_mul a)
        (ae_of_all _ (fun u => ih (neighbor x β u)))
    rw [List.length_cons, List.replicate_succ, walkFun, walkFun, List.map_cons, List.prod_cons,
      norm_mul, mul_assoc]
    change _ ≤ w.supNorm * (a * ((1 : ℂ) * avgFun β (walkFun β R f) x).re)
    rw [one_mul]
    exact mul_le_mul (w.norm_le_supNorm x) hb (norm_nonneg _) w.supNorm_nonneg

theorem walkIntegral_bound (β : ℝ) (L : List Weight) (s : ℝ) (hs : 0 < s) :
    ‖walkIntegral β L (returnKernel s)‖ ≤ (L.map Weight.supNorm).prod *
      (walkIntegral β (List.replicate L.length (Weight.ofC 1)) (returnKernel s)).re := by
  let R := List.replicate L.length (Weight.ofC 1)
  let a := (L.map Weight.supNorm).prod
  have hR := walk_diagonal_integrable β R (returnKernel s)
  unfold walkIntegral
  rw [show Complex.re = RCLike.re (K := ℂ) from rfl, ← integral_re hR, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hR.re.const_mul a) (ae_of_all _ ?_)
  intro x
  exact walkFun_dom β L ⟨fun y => returnKernel s (x,y), by fun_prop⟩ (returnKernel_norm s hs x) x

private theorem return_limit (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    Tendsto (fun s => walkIntegral β L (returnKernel s)) (𝓝[>] (0 : ℝ))
      (𝓝 (closedWalk β L)) := by
  rw [closedWalk_trace β h L hn]
  exact closedWalk_limit β h L hn

/-- Domination by the return mass of the unweighted walk of the same length. -/
theorem closedWalk_bound (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) :
    ‖closedWalk β L‖ ≤ (L.map Weight.supNorm).prod *
      (closedWalk β (List.replicate L.length (Weight.ofC 1))).re := by
  have hR := return_limit β h (List.replicate L.length (Weight.ofC 1)) (by simpa)
  exact le_of_tendsto_of_tendsto (return_limit β h L hn).norm
    ((Complex.continuous_re.continuousAt.tendsto.comp hR).const_mul _)
    (eventually_mem_nhdsWithin.mono fun s hs => walkIntegral_bound β L s hs)

theorem closedWalk_norm (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (n : ℕ) (hn : 6 ≤ n) :
    ‖closedWalk β (List.replicate n (Weight.ofC 1))‖ =
      (closedWalk β (List.replicate n (Weight.ofC 1))).re := by
  apply le_antisymm _ (Complex.re_le_norm _)
  simpa using closedWalk_bound β h (List.replicate n (Weight.ofC 1)) (by simpa)

theorem closedWalk_nonneg (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (n : ℕ) (hn : 6 ≤ n) :
    0 ≤ (closedWalk β (List.replicate n (Weight.ofC 1))).re := by
  rw [← closedWalk_norm β h n hn]
  exact norm_nonneg _

theorem closedWalk_im (β : ℝ) (h : 0 < β ∧ β < Real.pi)
    (n : ℕ) (hn : 6 ≤ n) :
    (closedWalk β (List.replicate n (Weight.ofC 1))).im = 0 := by
  have he := Complex.normSq_eq_norm_sq (closedWalk β (List.replicate n (Weight.ofC 1)))
  rw [Complex.normSq_apply, closedWalk_norm β h n hn, sq, add_eq_left] at he
  exact mul_self_eq_zero.mp he

end Pendulum.Spherical
