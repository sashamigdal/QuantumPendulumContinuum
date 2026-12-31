module

public import Spherical.VorticityUniform

/-!
# The uncut mesh of marks

Pair successive even and odd sites and include site 1 in the first
pair. The doubled first cell is harmless for the integrable majorant.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

def markMajorant (x : ℝ) := 1+1/Real.sqrt (min x (1-x))

theorem markMajorant_one (x : ℝ) : 1 ≤ markMajorant x :=
  le_add_of_nonneg_right (by positivity)

private theorem compare_marks {j k m : ℕ} (hk : 1 ≤ k) (hj : k < j)
    (hl : min k (j-k) ≤ m) (hr : min k (j-k) + m ≤ 2*j) :
    markMajorant ((m:ℝ)/(↑(2*j:ℕ))) ≤ 2*markMajorant ((k:ℝ)/j) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkj : (k:ℝ) < j := by exact_mod_cast hj
  have hy : 0 < min ((k:ℝ)/j) (1-k/j) :=
    lt_min (by positivity) (sub_pos.mpr ((div_lt_one hjp).mpr hkj))
  have hx : min ((k:ℝ)/j) (1-k/j) ≤ 2*min ((m:ℝ)/(↑(2*j:ℕ))) (1-m/(↑(2*j:ℕ))) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),le_min_iff]
    rcases le_total k (j-k) with h | h
    · rw [min_eq_left h] at hl hr
      have hl' : (k:ℝ) ≤ m := by exact_mod_cast hl
      have hr' : (k:ℝ)+m ≤ 2*j := by exact_mod_cast hr
      constructor <;> apply (min_le_left _ _).trans <;> push_cast <;> field_simp <;> linarith
    · rw [min_eq_right h] at hl hr
      have hl' : (j:ℝ)-k ≤ m := by
        rw [← Nat.cast_sub hj.le]; exact_mod_cast hl
      have hr' : (j:ℝ)-k+m ≤ 2*j := by
        rw [← Nat.cast_sub hj.le]; exact_mod_cast hr
      constructor <;> apply (min_le_right _ _).trans <;> push_cast <;> field_simp <;> linarith
  have hz : 0 < min ((m:ℝ)/(↑(2*j:ℕ))) (1-m/(↑(2*j:ℕ))) := by linarith
  unfold markMajorant
  rw [mul_add,mul_one]
  refine add_le_add (by norm_num) ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    Real.sqrt_le_iff, mul_pow,Real.sq_sqrt hz.le]
  exact ⟨by positivity,by linarith⟩

private theorem all_marks (f : ℕ → ℂ) {j : ℕ} (hj : 1 < j) :
    (∑ m ∈ Ico 1 (2*j), f m) / ((2*j:ℕ):ℂ) =
    (∑ k ∈ Ico 1 j, (f (2*k) + f (2*k+1) + (if k = 1 then f 1 else 0))/2) / (j:ℂ) := by
  have h' (n : ℕ) : ∑ i ∈ range (2*n), f i = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,add_assoc]
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ 2*j),← Finset.sum_div,sum_add_distrib,
    sum_ite_eq' _ 1,ite_eq_left (mem_Ico.mpr ⟨le_rfl,hj⟩),
    sum_Ico_eq_sub _ hj.le,h']
  simp only [sum_range_one,mul_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem parity_average_singular {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {F : Bool → ℝ → ℂ} {C : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ n, Even (N n))
    (hc : 0 < C)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m < N n → ‖f n m‖ ≤ C * markMajorant ((m:ℝ)/N n))
    (hf : ∀ x : ℝ, 0 < x → x < 1 → ∀ (b : Bool) (m : ℕ → ℕ),
      (∀ᶠ n in atTop, evenMark (m n) = b) →
      Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x) →
      Tendsto (fun n => f n (m n)) atTop (𝓝 (F b x))) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), f n m) / (N n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, (F true x + F false x)/2)) := by
  let j := fun n => N n/2
  let g := fun n k => (f n (2*k) + f n (2*k+1) + (if k = 1 then f n 1 else 0))/2
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (2*k))] with n hn
    unfold j
    omega
  have heq (n) : 2*j n = N n := Nat.two_mul_div_two_of_even (he n)
  have hg : ∀ᶠ n in atTop, ∀ k : ℕ, 1 ≤ k → k < j n → ‖g n k‖ ≤
      3*C * markMajorant ((k:ℝ)/j n) := by
    filter_upwards [hb] with n hn
    intro k hk hk'
    rw [← heq n] at hn
    let D := 2*C*markMajorant ((k:ℝ)/j n)
    have hb' (m : ℕ) (hl : min k (j n-k) ≤ m) (hr : min k (j n-k)+m ≤ 2*j n) :
        ‖f n m‖ ≤ D := by
      refine (hn _ (by omega) (by omega)).trans
        ((mul_le_mul_of_nonneg_left (compare_marks hk hk' hl hr) hc.le).trans_eq ?_)
      unfold D
      ring
    have ht : ‖if k = 1 then f n 1 else 0‖ ≤ D := by
      split
      · exact hb' _ (by omega) (by omega)
      · rw [norm_zero]
        exact (norm_nonneg _).trans (hb' (2*k) (by omega) (by omega))
    unfold g
    rw [norm_div, Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    refine (norm_add_le_of_le (norm_add_le_of_le (hb' (2*k) (by omega) (by omega))
      (hb' (2*k+1) (by omega) (by omega))) ht).trans_eq ?_
    unfold D
    ring
  have hlim : Tendsto (fun n => (∑ k ∈ Ico 1 (j n), g n k) / (j n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, (F true x + F false x)/2)) := by
    refine mark_average_singular (C := 3*C) hj hg ?_
    intro x hx hy k hk
    have ht : Tendsto (fun n => (↑(2*k n):ℝ) / N n) atTop (𝓝 x) := by
      refine hk.congr' (.of_forall fun n => ?_)
      dsimp only
      rw [← heq n,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num)]
    have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    have hs := ht.add (hN'.const_div_atTop 1)
    rw [add_zero] at hs
    have h₂ := hf x hx hy true (fun n => 2*k n) (.of_forall fun n => by simp [evenMark]) ht
    have h₃ := hf x hx hy false (fun n => 2*k n+1)
      (.of_forall fun n => by simp [evenMark]) (hs.congr' (.of_forall fun n => by
        simp only [Nat.cast_add,Nat.cast_one,add_div]))
    refine ((h₂.add h₃).div_const 2).congr' ?_
    have hj' : Tendsto (fun n => (j n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hj
    filter_upwards [(hj'.const_div_atTop 1).eventually_lt_const (half_pos hx),
      hk.eventually_const_lt (show x/2 < x by linarith)] with n ha hb'
    have hn : k n ≠ 1 := by
      intro he'
      rw [he',Nat.cast_one] at hb'
      exact ha.not_ge hb'.le
    simp [g,hn]
  refine hlim.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 1)] with n hn
  rw [← heq n,all_marks _ hn]

/-- The arithmetic means of the two endpoint singularities are bounded
by one constant independent of the mesh. -/
theorem markMajorant_average :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Ico 1 N, markMajorant ((m:ℝ)/N)) / N ≤ K := by
  let B : ℝ → ℂ := fun x => ↑(markMajorant x)
  have ht : Tendsto (fun N : ℕ => (∑ m ∈ Ico 1 N, B ((m:ℝ)/N)) / (N:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, B x)) := by
    refine mark_average_singular (N := id) (C := 1) tendsto_id ?_ ?_
    · refine .of_forall fun n m _ _ => ?_
      unfold B
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (markMajorant_one _)),one_mul]
      rfl
    · intro x hx hy m hm
      have hp : 0 < min x (1-x) := lt_min hx (by linarith)
      exact (show ContinuousAt B x by
        unfold B markMajorant
        fun_prop (disch := positivity)).tendsto.comp hm
  let K := ‖∫ x in Set.Ioo (0:ℝ) 1, B x‖ + 1
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [ht.norm.eventually_le_const (show ‖∫ x in Set.Ioo (0:ℝ) 1, B x‖ < K by
    unfold K; linarith)] with N hn
  unfold B at hn
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

end Pendulum.Spherical
