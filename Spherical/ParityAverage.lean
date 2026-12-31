module

public import Spherical.VorticityUniform

/-!
# Pairing the even and odd meshes of marks

Group two successive marks, taking half the sum of their values.
A continuous cutoff supported inside the interval of separations
vanishes at the first site for all sufficiently large N.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

private theorem group_marks (f : ℕ → ℂ) {j : ℕ} (hj : 0 < j) (h : f 1 = 0) :
    (∑ m ∈ Ico 1 (2*j), f m) / ((2*j:ℕ):ℂ) =
    (∑ k ∈ Ico 1 j, (f (2*k) + f (2*k+1))/2) / (j:ℂ) := by
  have h' (n : ℕ) : ∑ i ∈ range (2*n), f i = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,add_assoc]
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ 2*j),← Finset.sum_div,
    sum_Ico_eq_sub _ hj,h']
  simp only [sum_range_one,mul_zero,zero_add,h,add_zero,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem parity_average {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {F : Bool → ℝ → ℂ} {C : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ n, Even (N n))
    (h₁ : ∀ᶠ n in atTop, f n 1 = 0)
    (hb : ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m < N n → ‖f n m‖ ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x < 1 → ∀ (b : Bool) (m : ℕ → ℕ),
      (∀ᶠ n in atTop, evenMark (m n) = b) →
      Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x) →
      Tendsto (fun n => f n (m n)) atTop (𝓝 (F b x))) :
    Tendsto (fun n => (∑ m ∈ Ico 1 (N n), f n m) / (N n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, (F true x + F false x)/2)) := by
  let j := fun n => N n/2
  let g := fun n k => (f n (2*k) + f n (2*k+1))/2
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (2*k))] with n hn
    unfold j
    omega
  have heq (n) : 2*j n = N n := Nat.two_mul_div_two_of_even (he n)
  have hg : ∀ᶠ n in atTop, ∀ k : ℕ, 1 ≤ k → k < j n → ‖g n k‖ ≤ C := by
    filter_upwards [hb] with n hn
    intro k hk hk'
    have h := heq n
    unfold g
    rw [norm_div, Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    rw [mul_two]
    exact (norm_add_le _ _).trans (add_le_add (hn (2*k) (by omega) (by omega))
      (hn (2*k+1) (by omega) (by omega)))
  have hlim : Tendsto (fun n => (∑ k ∈ Ico 1 (j n), g n k) / (j n:ℂ)) atTop
      (𝓝 (∫ x in Set.Ioo (0:ℝ) 1, (F true x + F false x)/2)) := by
    refine mark_average hj hg ?_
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
    exact (h₂.add h₃).div_const 2
  refine hlim.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0),h₁] with n hn h
  rw [← heq n,group_marks _ hn h]

end Pendulum.Spherical
