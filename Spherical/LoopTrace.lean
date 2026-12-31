module

public import Spherical.LoopWord
public import Spherical.TrotterStrong

/-!
# Cyclic heat integrals as traces

Cut the cycle immediately before its last transition. Expansion of
that one kernel in the uniform norm yields the finite degree sums of
the trace. Every positive transition has a Hilbert–Schmidt square root,
so the diagonal series is absolutely convergent.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace

private abbrev Func := C(Point,ℂ)

/-- Weighted heat evolution with a terminal function and an arbitrary
number of prescribed positive time intervals. -/
private def action : List Step → Func →L[ℂ] Func
  | [] => 1
  | p::L => (ContinuousLinearMap.mul ℂ Func p.2).comp ((q p.1).comp (action L))

private theorem action_cons (p : Step) (L : List Step) (f : Func) :
    action (p::L) f = p.2 * q p.1 (action L f) := rfl

private theorem transform_action (L : List Step) (hp : ∀ p ∈ L, 0 < p.1) (f : Func) :
    transformC (action L f) = opWord L (transformC f) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hq := fourier_q (hp p List.mem_cons_self) (action L f)
    rw [ih (fun p h => hp p (List.mem_cons_of_mem _ h))] at hq
    rw [action_cons]
    change fourier (includeC (p.2 * _)) = (Weight.ofC p.2).matrix
      (heatOp p.1 (opWord L (transformC f)))
    rw [← Weight.matrix_ofC, ← hq]
    rfl

private theorem action_last (L : List Step) (p : Step) (hp : 0 < p.1) (x z : Point) :
    kernelWord (L ++ [p]) x z = action L (p.2 * row z (K p.1)) x := by
  induction L generalizing x with
  | nil =>
    change p.2 x * K p.1 (x,z) = p.2 x * K p.1 (z,x)
    rw [K_symm hp]
  | cons a L ih =>
    have eq (M : List Step) (hM : M ≠ []) :
        kernelWord (a::M) x z = a.2 x * ∫ y, K a.1 (x,y) * kernelWord M y z ∂uniform := by
      cases M with
      | nil => contradiction
      | cons => rfl
    rw [List.cons_append, eq _ (by simp), action_cons, mul_apply, q_apply]
    simp_rw [ih]

/-- Evaluate a continuous operator on rows of a continuous kernel and
restrict to the diagonal. -/
private def closing (A : Func →L[ℂ] Func) : C(Point × Point,ℂ) →L[ℂ] Func :=
  LinearMap.mkContinuous
    ({ toFun G := ⟨fun x => A (row x G) x, by
        have h : Continuous (fun x => row x G) := (ContinuousMap.curry G).continuous
        exact (A.continuous.comp h).eval continuous_id⟩
       map_add' := by
        intro G H
        ext x : 1
        simp only [ContinuousMap.coe_mk, map_add, add_apply]
       map_smul' := by
        intro c G
        ext x : 1
        simp only [ContinuousMap.coe_mk, map_smul, smul_apply, RingHom.id_apply] }
      : C(Point × Point,ℂ) →ₗ[ℂ] Func)
    ‖A‖ fun G => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      exact ((A (row x G)).norm_coe_le_norm x).trans ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg G)).mpr
          (fun y => G.norm_coe_le_norm (x,y))) (norm_nonneg A)))

private def cut (L : List Step) (p : Step) : C(Point × Point,ℂ) →L[ℂ] ℂ :=
  mean.comp (closing ((action L).comp (ContinuousLinearMap.mul ℂ Func p.2)))

private theorem cut_apply (L : List Step) (p : Step) (G : C(Point × Point,ℂ)) :
    cut L p G = ∫ x, action L (p.2 * row x G) x ∂uniform := rfl

private theorem opWord_last (L : List Step) (p : Step) :
    opWord (L ++ [p]) = opWord L * (Weight.ofC p.2).matrix * heatOp p.1 := by
  simp [opWord,List.prod_append,mul_assoc]

private theorem cut_mode (L : List Step) (hL : ∀ u ∈ L, 0 < u.1) (p : Step) (i : ℕ) :
    cut L p ((star (mode i)).comp ContinuousMap.fst * (mode i).comp ContinuousMap.snd) =
      diagonal (opWord L * (Weight.ofC p.2).matrix) i := by
  let f := action L (p.2 * mode i)
  have h : fourier (includeC f) = (opWord L * (Weight.ofC p.2).matrix) (basis i) := by
    change transformC (action L _) = opWord L ((Weight.ofC p.2).matrix (basis i))
    rw [transform_action L hL, ← fourier_mode, Weight.matrix_ofC]
    rfl
  have hd : diagonal (opWord L * (Weight.ofC p.2).matrix) i = fourier (includeC f) i := by
    rw [h, diagonal]
    simp [basis, lp.inner_single_left, RCLike.inner_apply]
  rw [cut_apply, hd, fourier_continuous_apply]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change action L (p.2 * (conj (mode i x) • mode i)) x = _
  rw [mul_smul_comm, map_smul, smul_apply]
  rfl

private theorem diagonal_last (L : List Step) (p : Step) (hp : 0 < p.1) (i : ℕ) :
    diagonal (opWord (L ++ [p])) i =
      (freeHeat p.1 i.sqrt : ℂ) * diagonal (opWord L * (Weight.ofC p.2).matrix) i := by
  rw [opWord_last, diagonal, diagonal, mul_apply_eq_comp,
    heatOp_basis hp.le, map_smul, inner_smul_right]

private theorem heat_class {s : ℝ} (hs : 0 < s) : TraceClass (heatOp s) := by
  have h := heatOp_hs (half_pos hs)
  refine ⟨_,_,h,h,?_⟩
  rw [← sq, heat_power (half_pos hs).le, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]

theorem word_class (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1) :
    TraceClass (opWord L) := by
  cases L with
  | nil => contradiction
  | cons p L =>
    exact ((heat_class (hp p List.mem_cons_self)).left (Weight.ofC p.2).matrix).right (opWord L)

private theorem by_degree (d : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range (n^2), d i = ∑ l ∈ range n, ∑ j ∈ range (2*l+1), d (l*l+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring, sum_range_add, ih, sum_range_succ _ n, sq]

/-- A finite loop with the prescribed time intervals and vertex
weights has the trace of the ordered product. -/
theorem word_trace (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1) :
    (∫ x, kernelWord L x x ∂uniform) = diagonalTrace (opWord L) := by
  have hd : Summable (diagonal (opWord L)) := (word_class L hne hp).summable
  induction L using List.reverseRecOn with
  | nil => contradiction
  | append_singleton L p _ =>
    have hL : ∀ u ∈ L, 0 < u.1 := fun u h => hp u (by simp [h])
    have ht : 0 < p.1 := hp p (by simp)
    have hsq := hd.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    have hdeg := ((cut L p).hasSum (K_sum ht)).tendsto_sum_nat
    simp_rw [action_last L p ht]
    rw [← cut_apply]
    apply tendsto_nhds_unique hdeg
    refine hsq.congr' (.of_forall ?_)
    intro n
    simp only [Function.comp_apply, by_degree, map_smul, zonalKernel_sum, map_sum, smul_eq_mul,
      mul_sum, cut_mode L hL, diagonal_last L p ht]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j hj
    rw [Nat.sqrt_add_eq l (by have := mem_range.mp hj; omega)]

end Pendulum.Spherical.Loop
