module

public import Spherical.LoopContinuousGrid
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous versions of spherical processes

The fourth moment of a single increment is at most quadratic in the
time gap. On a dyadic mesh the sum over the edges therefore has
expectation O(2⁻ⁿ). Markov's inequality and the first Borel–Cantelli
lemma give the hypotheses for dyadic chaining on a single set of
probability one. A separate fixed-time estimate shows agreement with
the original process at each time.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace LoopGrid

private theorem decay {F : ℕ → Ω → ℝ} (hn : ∀ n ω, 0 ≤ F n ω)
    (hi : ∀ n, Integrable (F n) μ) {K : ℝ}
    (hb : ∀ n, (∫ ω, F n ω ∂μ) ≤ K * (1/2:ℝ)^n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F n ω ≤ (rate^n)^4 := by
  let S := fun n => {ω | (rate^n)^4 ≤ F n ω}
  have hgeom := summable_geometric_of_lt_one (r := (1/2:ℝ) / rate^4)
    (by norm_num [rate]) (by norm_num [rate])
  have hs : Summable (fun n => μ.real (S n)) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hgeom.mul_left K)
    intro n
    have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall (hn n)) (hi n)
      ((rate^n)^4)).trans (hb n)
    rw [div_pow, ← pow_mul, Nat.mul_comm 4 n, pow_mul, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos (pow_pos rate_pos _) _)).mpr (by rw [mul_comm]; exact h)
  have hne : ∑' n, μ (S n) ≠ ⊤ := by
    have hx := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hx
    rw [← hx]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hne] with ω hω
  exact hω.mono fun _ h => le_of_not_ge h

private theorem fourth_integrable {f g : Ω → Point} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω => dist (f ω) (g ω) ^ 4) μ := by
  refine Integrable.of_bound (((hf.dist hg).pow_const (4:ℕ)).aestronglyMeasurable)
    ((2:ℝ)^4) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ dist_nonneg (diameter_bound _ _) _

variable (Z : ℝ → Ω → Point) {K : ℝ}
  (hm : ∀ t ∈ Icc (0:ℝ) 1, Measurable (Z t))
  (h4 : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    (∫ ω, dist (Z s ω) (Z t ω) ^ 4 ∂μ) ≤ K * (s-t)^2)

include hm h4 in
private theorem good_ae : ∀ᵐ ω ∂μ, Good (fun t => Z t ω) := by
  let D (n k : ℕ) (ω : Ω) := dist (Z (tick n k) ω) (Z (tick n (k+1)) ω) ^ 4
  let F (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2^n), D n k ω
  have hi (n : ℕ) (k : ℕ) (hk : k ∈ Finset.range (2^n)) : Integrable (D n k) μ := by
    have hk' := Finset.mem_range.mp hk
    exact fourth_integrable (hm _ (tick_mem n hk'.le)) (hm _ (tick_mem n hk'))
  have hn (n k : ℕ) (ω : Ω) : 0 ≤ D n k ω := by unfold D; positivity
  have hb (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ K * (1/2:ℝ)^n := by
    unfold F
    rw [integral_finsetSum _ (hi n)]
    calc _ ≤ ∑ _k ∈ Finset.range (2^n), K * (1/(2:ℝ)^n)^2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            refine (h4 _ (tick_mem n hk'.le) _ (tick_mem n hk')).trans_eq ?_
            unfold tick
            push_cast
            ring
         _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            rw [div_pow (1:ℝ) 2 n, one_pow]
            field_simp
  have he := decay (F := F) (fun n ω => Finset.sum_nonneg fun _ _ => hn n _ ω)
    (fun n => integrable_finsetSum _ (hi n)) hb
  filter_upwards [he] with ω hω
  refine hω.mono fun n h k hk => ?_
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (pow_pos rate_pos n).le
  exact (Finset.single_le_sum (f := fun j => D n j ω) (fun j _ => hn n j ω)
    (Finset.mem_range.mpr hk)).trans h

include hm h4 in
private theorem fixed_time (hK : 0 ≤ K) (x : UnitTime) :
    ∀ᵐ ω ∂μ, Tendsto (sample (fun s => Z s ω) x) atTop (𝓝 (Z x ω)) := by
  let F (n : ℕ) (ω : Ω) := dist (Z (tick n (index n x)) ω) (Z x ω) ^ 4
  have hi (n : ℕ) : Integrable (F n) μ :=
    fourth_integrable (hm _ (tick_mem n (index_le n x))) (hm _ x.2)
  have hb (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ K * (1/2:ℝ)^n := by
    refine (h4 _ (tick_mem n (index_le n x)) _ x.2).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    rw [div_pow,one_pow,← sq_abs]
    have hn : 1 / (2:ℝ)^n ≤ 1 := one_div_le_one_div_of_le (by norm_num)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans_eq (by norm_num)
    exact (pow_le_pow_left₀ (abs_nonneg _) (tick_close n x) 2).trans (sq_le (by positivity) hn)
  have he := decay (F := F) (fun n ω => by unfold F; positivity) hi hb
  filter_upwards [he] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt)
  exact hω.mono fun n h => le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (pow_pos rate_pos n).le h

include hm h4 in
theorem unit_version (hK : 0 ≤ K) :
    ∃ Y : UnitTime → Ω → Point, (∀ x, Measurable (Y x)) ∧
      (∀ ω, Continuous (fun x => Y x ω)) ∧ ∀ x : UnitTime, Y x =ᵐ[μ] Z x := by
  classical
  have he := good_ae Z hm h4
  rw [ae_iff] at he
  obtain ⟨A,hA,hme,h0⟩ := exists_measurable_superset_of_null he
  let W (t : ℝ) : Ω → Point := A.piecewise (fun _ => north) (Z t)
  have hw (ω : Ω) : Good (fun t => W t ω) := by
    by_cases ha : ω ∈ A
    · simp only [W, piecewise_eq_of_mem _ _ _ ha]
      exact .of_forall fun n _ _ => by rw [dist_self]; exact (pow_pos rate_pos n).le
    · simp only [W, piecewise_eq_of_notMem _ _ _ ha]
      exact of_not_not fun h => ha (hA h)
  choose Y hY hlim using fun ω => path_limit (hw ω)
  refine ⟨fun x ω => Y ω x,fun x => ?_,hY,fun x => ?_⟩
  · exact measurable_of_tendsto_metrizable
      (f := fun n ω => sample (fun t => W t ω) x n)
      (fun n => Measurable.piecewise hme measurable_const (hm _ (tick_mem n (index_le n x))))
      (tendsto_pi_nhds.mpr fun ω => hlim ω x)
  · have ha : ∀ᵐ ω ∂μ, ω ∉ A := by simpa [ae_iff] using h0
    filter_upwards [ha, fixed_time Z hm h4 hK x] with ω hω ht
    have hy := hlim ω x
    simp only [W, piecewise_eq_of_notMem _ _ _ hω] at hy
    exact tendsto_nhds_unique hy ht

end LoopGrid

/-- A continuous version of the process on [0,T], extended constantly
outside that interval. The agreement is almost sure at each fixed time. -/
theorem loop_continuous (Z : ℝ → Ω → Point) {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hm : ∀ s ∈ Icc 0 T, Measurable (Z s))
    (h4 : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (∫ ω, dist (Z s ω) (Z t ω) ^ 4 ∂μ) ≤ C * (s-t)^2) :
    ∃ Y : ℝ → Ω → Point, (∀ s, Measurable (Y s)) ∧
      (∀ ω, Continuous (fun s => Y s ω)) ∧ ∀ s ∈ Icc 0 T, Y s =ᵐ[μ] Z s := by
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : T*x ∈ Icc 0 T :=
    ⟨mul_nonneg hT.le hx.1, mul_le_of_le_one_right hT.le hx.2⟩
  obtain ⟨Y,hY,hc,ha⟩ := LoopGrid.unit_version (μ := μ) (fun t => Z (T*t)) (K := C*T^2)
    (fun x hx => hm _ (hg x hx)) (fun x hx y hy =>
      (h4 _ (hg x hx) _ (hg y hy)).trans_eq (by ring)) (by positivity)
  let g (s : ℝ) := projIcc 0 1 zero_le_one (s / T)
  have hg' : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min (continuous_id.div_const _))
  refine ⟨fun s => Y (g s), fun s => hY _, fun ω => (hc ω).comp hg', ?_⟩
  intro s hs
  have h : s/T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have he := ha (g s)
  simpa [g,projIcc_of_mem _ h,mul_div_cancel₀ _ hT.ne'] using he

end Pendulum.Spherical
