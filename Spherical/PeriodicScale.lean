module

public import Spherical.PhysicalAngles

/-!
# Choice of spacing for the polar cutoffs

Use the integer part of s N^(1−ε) with s at most both 1 and √d.
The exponential from the complete blocks absorbs every fixed inverse
power of β above N^(−R). Smaller angles are integrated separately.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

private theorem exp_scale {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (u : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^u * Real.exp (-c*(N:ℝ)^ε) ≤ (N:ℝ)^(-3+4*ε) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((u-(-3+4*ε))/ε) c hc).comp ht
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with N hn hp
  have hp' : (0:ℝ) < N := by positivity
  simp only [Function.comp_apply,← Real.rpow_mul hp'.le,mul_div_cancel₀ _ he.ne',
    Real.rpow_sub hp',div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (N:ℝ)^(-3+4*ε)),
    one_mul] at hn
  exact hn

theorem periodic_scale {ε R c d K : ℝ} (hε : 0 < ε) (he : ε < 1) (hR : 2 ≤ R)
    (hc : 0 < c) (hd : 0 < d) (_hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, 0 < β → (N:ℝ)^(-R) ≤ β →
      β ≤ (N:ℝ)^(-2+2*ε) → ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ K*k ≤ (N:ℝ) ∧ β*k^2 ≤ d ∧
      (N:ℝ)/k^4 ≤ B*N^(-3+4*ε) ∧
      (β^4)⁻¹ * Real.exp (-c*((N:ℝ)/k)) ≤ B*N^(-3+4*ε) ∧
      Real.exp (-c*((N:ℝ)/k)) ≤ B*N^(-3+4*ε) := by
  let s := min 1 (Real.sqrt d)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have hs'' : s^2 ≤ d := (pow_le_pow_left₀ hs.le (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt hd.le)
  have ht : Tendsto (fun N : ℕ => s*(N:ℝ)^(1-ε)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1-ε)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hs
  have ht' : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  let B := 1+(2/s)^4
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht'.eventually (eventually_ge_atTop K),
    exp_scale hε hc (4*R), eventually_ge_atTop 1] with N hN hK' hlim hN'
  intro β hb hl hu
  let n := (N:ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast hN'
  have hp : 0 < n := zero_lt_one.trans_le hn
  let k := ⌊s*n^(1-ε)⌋₊
  have hlo : s*n^(1-ε)/2 ≤ k := by
    change 2 ≤ s*n^(1-ε) at hN
    unfold k
    linarith [Nat.lt_floor_add_one (s*n^(1-ε))]
  have hkp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hhi : (k:ℝ) ≤ s*n^(1-ε) := Nat.floor_le (by positivity)
  have hk : (k:ℝ) ≤ n^(1-ε) := hhi.trans (mul_le_of_le_one_left (by positivity) hs')
  have hd' : n^ε*k ≤ n := by
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ n^ε)).trans_eq ?_
    rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]
  refine ⟨k,by exact_mod_cast hkp,?_,?_,?_,?_,?_,?_⟩
  · have h : (k:ℝ) ≤ n := hk.trans ((Real.rpow_le_rpow_of_exponent_le hn
      (by linarith : 1-ε ≤ 1)).trans_eq (Real.rpow_one n))
    unfold n at h
    exact_mod_cast h
  · exact (mul_le_mul_of_nonneg_right hK' hkp.le).trans hd'
  · refine (mul_le_mul hu (pow_le_pow_left₀ hkp.le hhi 2) (sq_nonneg _) (by positivity)).trans ?_
    change n^(-2+2*ε)*(s*n^(1-ε))^2 ≤ d
    rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      show -2+2*ε+(1-ε)*(↑(2:ℕ):ℝ) = 0 by push_cast; ring,Real.rpow_zero,mul_one]
    exact hs''
  · refine (div_le_div_of_nonneg_left hp.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo 4)).trans ?_
    calc
      n / (s*n^(1-ε)/2)^4 = (2/s)^4*n^(-3+4*ε) := by
        rw [show -3+4*ε = 1-(1-ε)*(↑(4:ℕ):ℝ) by push_cast; ring,
          Real.rpow_sub hp 1 ((1-ε)*(↑(4:ℕ):ℝ)),Real.rpow_one,Real.rpow_mul_natCast hp.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have h₁ : (β^4)⁻¹ ≤ n^(4*R) := by
      refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl 4)).trans_eq ?_
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_neg hp.le]
      push_cast
      ring_nf
    exact (mul_le_mul h₁ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      ((le_div_iff₀ hkp).mpr hd') (by linarith))) (by positivity) (by positivity)).trans
        (hlim.trans (le_mul_of_one_le_left (by positivity) hB))
  · have h₁ : 1 ≤ n^(4*R) := Real.one_le_rpow hn (by linarith)
    calc
      _ ≤ n^(4*R) * Real.exp (-c*n^ε) := by
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((le_div_iff₀ hkp).mpr hd')
          (by linarith))).trans (le_mul_of_one_le_left (by positivity) h₁)
      _ ≤ _ := hlim.trans (le_mul_of_one_le_left (by positivity) hB)

end Pendulum.Spherical
