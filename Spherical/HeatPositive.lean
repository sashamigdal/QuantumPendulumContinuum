module

public import Spherical.HeatKernel

/-!
# Nonnegativity of the spherical heat kernel

On a finite sum of modes, many small independent spherical steps converge
to the heat integral. Each step preserves real lower bounds. Density then
gives the same property for continuous tests. Testing against the negative
part of the kernel proves pointwise nonnegativity.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology TangentFrame
open scoped ComplexConjugate

theorem returnKernel_im (s : ℝ) (hs : 0 < s) (x y : Point) :
    (returnKernel s (x,y)).im = 0 := by
  have h : conj (returnKernel s (x,y)) = returnKernel s (x,y) := by
    rw [returnKernel_apply s hs, Complex.conj_tsum]
    simp only [map_mul, map_add, map_ofNat, map_natCast, map_one, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.mp h

private theorem cmap_int (f : C(Point,ℂ)) : Integrable f uniform :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def sphericalMean : C(Point,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (⟨⟨fun f : C(Point,ℂ) => ∫ z, f z ∂uniform, by
      intro f g
      exact integral_add (cmap_int f) (cmap_int g)⟩,
      by intro c f; exact integral_const_mul c f⟩ : C(Point,ℂ) →ₗ[ℂ] ℂ)
    1 fun f => by
      change ‖∫ z, f z ∂uniform‖ ≤ 1 * ‖f‖
      simpa only [one_mul, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := uniform)
          (ae_of_all _ (fun z => f.norm_coe_le_norm z))

private def sliceAt (x : Point) : C(Point × Point,ℂ) →L[ℂ] C(Point,ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun z => (z,x), by fun_prop⟩

private def test (x : Point) (K : C(Point × Point,ℂ)) : C(Point,ℂ) →L[ℂ] ℂ :=
  sphericalMean.comp (ContinuousLinearMap.mul ℂ _ (sliceAt x K))

private theorem test_apply (x : Point) (K : C(Point × Point,ℂ)) (f : C(Point,ℂ)) :
    test x K f = ∫ z, K (z,x) * f z ∂uniform := rfl

private def against (x : Point) (f : C(Point,ℂ)) : C(Point × Point,ℂ) →L[ℂ] ℂ :=
  sphericalMean.comp (((ContinuousLinearMap.mul ℂ _).flip f).comp (sliceAt x))

private theorem against_mode (x : Point) (i k : ℕ) :
    against x (mode i) ((star (mode k)).comp ContinuousMap.fst *
      (mode k).comp ContinuousMap.snd) = if k = i then mode i x else 0 := by
  change (∫ z, conj (mode k z) * mode k x * mode i z ∂uniform) = _
  simp_rw [mul_comm _ (mode k x), mul_assoc]
  rw [integral_const_mul, mode_inner]
  split
  · subst k; simp
  · simp

private theorem against_zonal (x : Point) (i l : ℕ) :
    against x (mode i) (zonalKernel l) = if l = i.sqrt then mode i x else 0 := by
  rw [zonalKernel_sum, map_sum]
  simp only [against_mode]
  split
  next h =>
    subst l
    have hk := Finset.mem_range.mpr (Nat.lt_succ_of_le (slot_bound i))
    have heq : i.sqrt*i.sqrt + slot i = i := Nat.add_sub_of_le (Nat.sqrt_le i)
    rw [Finset.sum_eq_single_of_mem (slot i) hk]
    · simp [heq]
    · intro j _ hj
      simp [show i.sqrt*i.sqrt+j ≠ i by omega]
  next h =>
    apply Finset.sum_eq_zero
    intro j hj
    have hne : l*l+j ≠ i := by
      intro he
      subst i
      exact h (Nat.sqrt_add_eq l (by rw [Finset.mem_range] at hj; omega)).symm
    simp [hne]

private theorem test_mode (s : ℝ) (hs : 0 < s) (x : Point) (i : ℕ) :
    test x (returnKernel s) (mode i) = (freeHeat (4*s) i.sqrt : ℂ) * mode i x := by
  change against x (mode i) (returnKernel s) = _
  rw [← ((returnKernel_sum s hs).mapL (against x (mode i))).tsum_eq]
  simp [map_smul, against_zonal, smul_eq_mul, mul_ite]

private theorem circle_int (δ : ℝ) (f : C(Point,ℂ)) (x : Point) :
    Integrable (fun u => f (neighbor x δ u)) direction :=
  (f.continuous.comp (neighbor_continuous x δ)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private def avgStep (δ : ℝ) : Module.End ℂ C(Point,ℂ) where
  toFun := average δ
  map_add' f g := by
    ext x : 1
    exact integral_add (circle_int δ f x) (circle_int δ g x)
  map_smul' c f := by
    ext x : 1
    exact integral_const_mul c (fun u => f (neighbor x δ u))

private theorem avgStep_mode (δ : ℝ) (i k : ℕ) :
    (avgStep δ ^ k) (mode i) = (↑(p i.sqrt δ ^ k) : ℂ) • mode i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : avgStep δ (mode i) = (p i.sqrt δ : ℂ) • mode i := by
      ext x : 1
      exact average_mode δ i x
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hm, smul_smul, pow_succ, Complex.ofReal_mul]

private theorem avgStep_lower (δ : ℝ) (f : C(Point,ℂ)) (a : ℝ) (h : ∀ z, a ≤ (f z).re)
    (k : ℕ) (x : Point) : a ≤ ((avgStep δ ^ k) f x).re := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    let g := (avgStep δ ^ k) f
    change a ≤ RCLike.re (∫ u, g (neighbor x δ u) ∂direction)
    rw [← integral_re (circle_int δ g x)]
    have hconst : (∫ _u : Circle, a ∂direction) = a := by simp
    exact hconst.ge.trans (integral_mono (integrable_const _) (circle_int δ g x).re
      (fun u => ih (neighbor x δ u)))

private def scaleAngle (s : ℝ) (n : ℕ) := Real.sqrt (2*s / n)

private theorem scaled_limit (s : ℝ) (hs : 0 < s) (l : ℕ) :
    Tendsto (fun n : ℕ => p l (scaleAngle s n) ^ (2*n)) atTop (𝓝 (freeHeat (4*s) l)) := by
  apply free_mode_limit (r := fun n => n) (by positivity)
  · have h : Tendsto (fun n : ℕ => 2*s / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h' := h.sqrt
    rw [Real.sqrt_zero] at h'
    exact h'
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [scaleAngle, Real.sq_sqrt (by positivity)]
    field_simp
    ring

private theorem walk_limit_span (s : ℝ) (hs : 0 < s) (x : Point) (g : C(Point,ℂ))
    (hg : g ∈ Submodule.span ℂ (Set.range mode)) :
    Tendsto (fun n : ℕ => (avgStep (scaleAngle s n) ^ (2*n)) g x)
      atTop (𝓝 (test x (returnKernel s) g)) := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    simp only [avgStep_mode, smul_apply, smul_eq_mul, test_mode s hs]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (scaled_limit s hs i.sqrt)).mul_const _
  | zero =>
    simp only [map_zero]
    exact tendsto_const_nhds
  | add a b _ _ ha hb =>
    simp only [map_add, add_apply]
    exact ha.add hb
  | smul c a _ ha =>
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact ha.const_mul c

private theorem test_nonneg (s : ℝ) (hs : 0 < s) (x : Point) (f : C(Point,ℂ))
    (hf : ∀ z, 0 ≤ (f z).re) : 0 ≤ (test x (returnKernel s) f).re := by
  have h (g : C(Point,ℂ)) : -‖g-f‖ ≤ (test x (returnKernel s) g).re := by
    refine dense_modes.induction (P := fun h => -‖h-f‖ ≤ (test x (returnKernel s) h).re)
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) g
    intro a ha
    have hl (z : Point) : -‖a-f‖ ≤ (a z).re := by
      have ht := (Complex.re_le_norm ((f-a) z)).trans ((f-a).norm_coe_le_norm z)
      rw [sub_apply, Complex.sub_re, norm_sub_rev] at ht
      linarith only [ht, hf z]
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (walk_limit_span s hs x a ha)
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n => avgStep_lower _ _ _ hl _ x
  simpa using h f

/-- The density is pointwise nonnegative with respect to uniform probability.
The proof uses the geometric circle average to pass positivity to the heat
integral, then uses that every nonempty open set has positive measure. -/
theorem returnKernel_nonneg (s : ℝ) (hs : 0 < s) (x y : Point) :
    0 ≤ (returnKernel s (x,y)).re := by
  let K := sliceAt y (returnKernel s)
  let g (z : Point) : ℝ := (K z).re
  have cg : Continuous g := K.continuous.re
  let f : C(Point,ℂ) := ⟨fun z => ↑(max 0 (-g z)), by fun_prop⟩
  have h := test_nonneg s hs y f (by intro z; exact le_max_left _ _)
  rw [test_apply] at h
  change 0 ≤ RCLike.re (∫ z, (K*f) z ∂uniform) at h
  rw [← integral_re (cmap_int (K*f))] at h
  by_contra! hn
  change g x < 0 at hn
  have cp : Continuous (fun z => -((K*f) z).re) := (K*f).continuous.re.neg
  have nonneg : 0 ≤ fun z => -((K*f) z).re := by
    intro z
    change 0 ≤ -((K z) * ↑(max 0 (-g z))).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    change 0 ≤ -(g z * max 0 (-g z))
    rw [← neg_mul]
    rcases le_total 0 (-g z) with hz | hz
    · exact mul_nonneg hz (le_max_left _ _)
    · rw [max_eq_left hz, mul_zero]
  have hx : -((K*f) x).re ≠ 0 := by
    change -((K x) * ↑(max 0 (-g x))).re ≠ 0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      max_eq_right (neg_pos.mpr hn).le]
    exact neg_ne_zero.mpr (mul_ne_zero hn.ne (neg_ne_zero.mpr hn.ne))
  have hp := cp.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := uniform)
    (.of_compactSpace _) nonneg hx
  rw [integral_neg] at hp
  exact (not_lt_of_ge h) (neg_pos.mp hp)

theorem returnKernel_symm (s : ℝ) (hs : 0 < s) (x y : Point) :
    returnKernel s (x,y) = returnKernel s (y,x) := by
  rw [returnKernel_apply s hs, returnKernel_apply s hs, real_inner_comm]

theorem returnKernel_integral (s : ℝ) (hs : 0 < s) (x : Point) :
    (∫ y, returnKernel s (x,y) ∂uniform) = 1 := by
  have hm (y : Point) : mode 0 y = 1 := by
    simpa [rawNorm, raw, Polynomial.coeff_one] using mode_index 0 0 (by omega) y
  have h := test_mode s hs x 0
  rw [test_apply] at h
  simp only [hm, mul_one, Nat.sqrt_zero, freeHeat_zero, Complex.ofReal_one] at h
  simp_rw [returnKernel_symm s hs x]
  exact h

theorem returnKernel_norm (s : ℝ) (hs : 0 < s) (x y : Point) :
    ‖returnKernel s (x,y)‖ = (returnKernel s (x,y)).re := by
  have h := Complex.re_add_im (returnKernel s (x,y))
  rw [returnKernel_im s hs, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact (congrArg norm h.symm).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (returnKernel_nonneg s hs x y)])


private theorem test_bound (s : ℝ) (hs : 0 < s) (x : Point) (f : C(Point,ℂ)) :
    ‖test x (returnKernel s) f‖ ≤ ‖f‖ := by
  let K := sliceAt x (returnKernel s)
  have h : (∫ z, K z ∂uniform) = 1 := by
    change (∫ z, returnKernel s (z,x) ∂uniform) = 1
    simp_rw [← returnKernel_symm s hs x]
    exact returnKernel_integral s hs x
  rw [test_apply]
  refine (norm_integral_le_of_norm_le ((cmap_int K).re.mul_const ‖f‖) (ae_of_all _ ?_)).trans ?_
  · intro z
    rw [norm_mul]
    change ‖returnKernel s (z,x)‖ * ‖f z‖ ≤ (returnKernel s (z,x)).re * ‖f‖
    rw [← returnKernel_norm s hs]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (norm_nonneg _)
  · rw [integral_mul_const, integral_re (cmap_int K), h, RCLike.one_re, one_mul]

private theorem test_limit_span (f : C(Point,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range mode)) :
    TendstoUniformly (fun s x => test x (returnKernel s) f) f (𝓝[>] (0:ℝ)) := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun s : ℝ => ‖1 - (freeHeat (4*s) i.sqrt : ℂ)‖ * ‖mode i‖)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => ‖1 - (freeHeat (4*s) i.sqrt : ℂ)‖ * ‖mode i‖) := by
        unfold freeHeat
        fun_prop
      simpa [freeHeat] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    filter_upwards [eventually_mem_nhdsWithin, ht.eventually_lt_const hε] with s hs he
    intro x
    rw [dist_eq_norm, test_mode s hs, ← one_sub_mul, norm_mul]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((mode i).norm_coe_le_norm x) (norm_nonneg _)) he
  | zero =>
    simp only [map_zero]
    rw [Metric.tendstoUniformly_iff]
    exact fun ε he => Eventually.of_forall fun x y => by simp [he]
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | smul c a _ ha =>
    simp only [map_smul, smul_eq_mul]
    exact (ContinuousLinearMap.mul ℂ ℂ c).uniformContinuous.comp_tendstoUniformly ha

/-- The heat kernel is an approximate identity. Convergence of the integral
against a continuous test function is uniform in the initial point. -/
theorem returnKernel_approx (f : C(Point,ℂ)) :
    TendstoUniformly (fun s x => ∫ z, returnKernel s (x,z) * f z ∂uniform)
      f (𝓝[>] (0:ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨g,hg,hgf⟩ := Metric.mem_closure_iff.mp (dense_modes f) (ε/3) (by positivity)
  have ht := Metric.tendstoUniformly_iff.mp (test_limit_span g hg) (ε/3) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin, ht] with s hs he'
  intro x
  simp_rw [returnKernel_symm s hs x]
  let T := test x (returnKernel s)
  change dist (f x) (T f) < ε
  refine lt_of_le_of_lt (dist_triangle4 (f x) (g x) (T g) (T f)) ?_
  have hx : dist (f x) (g x) < ε/3 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hgf
  have hd : dist (T g) (T f) ≤ dist f g := by
    rw [dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact test_bound s hs x (f-g)
  have hm : dist (g x) (T g) < ε/3 := he' x
  linarith

/-- An exact heat multiplier at positive time, in physical coordinates. -/
theorem returnKernel_mode (s : ℝ) (hs : 0 < s) (x : Point) (i : ℕ) :
    (∫ z, returnKernel s (x,z) * mode i z ∂uniform) =
      (freeHeat (4*s) i.sqrt : ℂ) * mode i x := by
  simp_rw [returnKernel_symm s hs x]
  exact test_mode s hs x i

end Pendulum.Spherical
