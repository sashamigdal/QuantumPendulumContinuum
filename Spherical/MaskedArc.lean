module

public import Spherical.PeriodicMask

/-!
# Exponential damping on aligned stretches

After skipping at most 2k sites to align with the mask, split an
uninterrupted stretch into three powers of a masked block. Two powers
provide Hilbert–Schmidt smoothing, including all the masks. The third
is estimated by the mask contraction.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Finset SparsePolynomial

private theorem masked_smoothing {β : ℝ} (hp : 0 < β) (hu : β ≤ Real.pi/4)
    (a b : ℝ) {r k : ℕ} (hr : 4 ≤ r*(2*k)) :
    HS (maskedStep a β b k ^ r) ∧
    hsNorm (maskedStep a β b k ^ r) ≤ Real.sqrt (2 + 56 / (↑(r*(2*k):ℕ) * (gap * β^2))) := by
  let D := profile β
  obtain ⟨V,hV,h⟩ := profile_factor _ β hp hu (step_apply β hp hu)
  have hu' : ‖vertexOp (mask a k)‖ ≤ 1 := sparse_op_unit (mask_unit a k)
  have hstep {A : Op} {n : ℕ} (ha : D.Tests n A) (t : ℕ) :
      D.Tests (n+t) (A * physicalStep β b ^ t) := by
    induction t with
    | zero => simpa
    | succ t ih =>
      rw [pow_succ,← mul_assoc,physicalStep,fullStep_eq_step _ ⟨hp,hu⟩]
      have h' := D.tests_right (D.tests_clip (D.tests_right ih (phase_norm (2*b)).le)) hV
      simpa only [physicalStep,fullStep_eq_step _ ⟨hp,hu⟩,h,D,← mul_assoc,Nat.add_assoc] using h'
  have ht (j : ℕ) : D.Tests (j*(2*k)) (maskedStep a β b k ^ j) := by
    induction j with
    | zero => rw [pow_zero,zero_mul]; exact D.tests_zero norm_one.le
    | succ j ih =>
      rw [pow_succ,Nat.succ_mul,maskedStep,← mul_assoc (_ ^ j : Op)]
      exact hstep (D.tests_right ih hu') _
  have hg := gap_pos
  have hj : 0 < r*(2*k) := by omega
  exact D.tests_hs (ht r) fun n =>
    (profile_partial_sharp β hp hr n).trans (simplify_sqrt_bound (by positivity))

private theorem masked_trace {N k r : ℕ} {β b a c K : ℝ}
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) (hu : β ≤ Real.pi/4)
    (hc : 0 < c) (hK : 0 < K) (hk : 0 < k) (hr : 4 ≤ r*(2*k))
    (hN : (N:ℝ) ≤ K*↑(r*(2*k):ℕ))
    (hgap : ‖maskedStep a β b k‖ ≤ Real.exp (-c))
    {X Y : Op} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖diagonalTrace (X * maskedStep a β b k ^ (r+r+r) * Y)‖ ≤
      (8+224*K/gap) * (closedPathMeasure β hb N hs).real Set.univ *
        Real.exp (-(c/(2*K))*((N:ℝ)/k)) := by
  have hg := gap_pos
  have hp := hb.1
  have hn : 0 < N := by omega
  have hj' : 0 < r*(2*k) := by omega
  let W := (closedPathMeasure β hb N hs).real Set.univ
  have hlow := fullStep_trace_lower hb hs he
  rw [fullStep_trace_reflected hb hs he,← closedPathMeasure_trace _ hb _ hs,
    Complex.ofReal_re] at hlow
  have hw : 0 ≤ W := measureReal_nonneg
  have hscale : 2 + 56 / (↑(r*(2*k):ℕ) * (gap * β^2)) ≤ (8+224*K/gap)*W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    have ht : 56/(↑(r*(2*k):ℕ)*(gap*β^2)) ≤ 56*K/gap * (1/(N*β^2)) := by
      field_simp
      linarith only [hN]
    refine (add_le_add le_rfl ht).trans ?_
    calc
      _ ≤ (2 + 56*K/gap * (1/(N*β^2))) + (56*K/gap + 2*(1/(N*β^2))) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  obtain ⟨hh,hnorm⟩ := masked_smoothing hp hu a b hr
  refine long_trace hx hy hh (hnorm.trans (Real.sqrt_le_sqrt hscale)) (by positivity)
    ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hgap _).trans ?_))
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast at hN
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hN hc.le,hN]

private theorem aligned_part {i j k : ℕ} (hk : 0 < k) (hj : 12 ≤ j) (hk' : 2*k ≤ j) :
    ∃ s r : ℕ, 2*k ∣ s ∧ i ≤ s ∧ s+(r+r+r)*(2*k) ≤ i+6*j ∧
      4 ≤ r*(2*k) ∧ j ≤ 2*(r*(2*k)) := by
  let d := 2*k
  let s := i/d*d+d
  let r := j/d
  have hd : 0 < d := by unfold d; omega
  have h₁ : i ≤ s := (Nat.lt_div_mul_add hd).le
  have h₂ : s ≤ i+d := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₃ : r*d ≤ j := Nat.div_mul_le_self _ _
  have h₄ : j < r*d+d := Nat.lt_div_mul_add hd
  have h₅ : d ≤ r*d := Nat.le_mul_of_pos_left d (Nat.div_pos hk' hd)
  refine ⟨s,r,dvd_add (dvd_mul_left _ _) (dvd_refl _),h₁,?_,?_,?_⟩
  · rw [add_mul,add_mul]
    change s + (r*d+r*d+r*d) ≤ i + 6*j
    omega
  · change 4 ≤ r*d
    omega
  · change j ≤ 2*(r*d)
    omega

/-- Sparse tests with a constant physical phase on a half-walk.
The mask factors remain in the integrand at every site where they
are prescribed, including the sites occupied by a test. -/
theorem masked_sparse_tests {h c : ℝ} (hc : 0 < c) (D : ℕ) :
    ∃ C p K : ℝ, 0 < C ∧ 0 < p ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
        (k : ℕ), β ≤ Real.pi/4 → 0 < k → K*k ≤ N →
      (∀ b : ℝ, fastField h β b → ‖maskedStep |h| β b k‖ ≤ Real.exp (-c)) →
      ∀ (f : Fin N → C(Point,ℂ)), (∀ i x, ‖f i x‖ ≤ 1) →
        (∃ B : ℕ, ∃ b : ℝ, B+N/2 ≤ N ∧ fastField h β b ∧
          ∀ i : Fin N, B ≤ i.val → i.val < B+N/2 → f i = phaseFun (2*b)) →
        Tests (closedPathProbability β hb N hs he)
          (fun X => (∏ i, f i (X i)) * maskProduct |h| k X)
            D (C * Real.exp (-p*((N:ℝ)/k))) := by
  obtain ⟨K,hK,hsize⟩ := sparse_block_size D
  have hg := gap_pos
  refine ⟨8+224*(2*K)/gap,c/(2*(2*K)),2*K,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hsize] with N hN
  obtain ⟨j,hj,hr,ht⟩ := hN
  intro he hs β hb k hu hk hk' hgap f hf hfield L hL hunit
  have hk₂ : 2*k ≤ j := by
    have h : 2*(k:ℝ) ≤ j :=
      le_of_mul_le_mul_left (by linarith only [hk',hr] : K*(2*(k:ℝ)) ≤ K*j) hK
    exact_mod_cast h
  obtain ⟨B,b,hB,hb',hf'⟩ := hfield
  obtain ⟨i,hi,hi',hfree⟩ := sparse_block_free (B := B) L hL ht
  obtain ⟨s,r,hsk,hsi,hsr,hr',hr₂⟩ := aligned_part (i := i) hk hj hk₂
  let g : Fin N → C(Point,ℂ) := fun t => sparseFactors t L * f t
  have hu' (t : Fin N) (x : Point) : ‖g t x‖ ≤ 1 := by
    unfold g
    rw [mul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sparseFactors_unit L hunit t x)).trans (hf _ _)
  have hp (t : Fin N) (hl : s ≤ t.val) (hr : t.val < s+(r+r+r)*(2*k)) : g t = phaseFun (2*b) := by
    unfold g
    rw [sparseFactors_eq_one L t (hfree t (by omega) (by omega)),one_mul,
      hf' _ (by omega) (by omega)]
  have heq (X : Polygon N) : product L X * ((∏ i, f i (X i)) * maskProduct |h| k X) =
      ∏ t, (periodicMask N |h| k t * g t) (X t) := by
    simp only [g,mul_apply,prod_mul_distrib,sparseFactors_product,product,maskProduct]
    ring
  obtain ⟨X,Y,hX,hY,hword⟩ := masked_word (a := |h|) (β := β) hk g hu' hsk
    (by omega : s+(r+r+r)*(2*k) ≤ N) hp
  have hr₃ : (N:ℝ) ≤ 2*K*↑(r*(2*k):ℕ) := by
    have h : (j:ℝ) ≤ 2*↑(r*(2*k):ℕ) := by exact_mod_cast hr₂
    linarith only [hr,mul_le_mul_of_nonneg_left h hK.le]
  simp_rw [heq]
  rw [closedPathProbability_integral,closedPathMeasure_product,closedWalk_trace β hb _ (by simpa),
    hword,norm_div,← closedPathMeasure_mass β hb N hs,Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg]
  apply (div_le_iff₀ (zero_lt_one.trans_le (closedPathMeasure_ge_one β hb N hs he))).mpr
  rw [mul_right_comm]
  exact masked_trace hb hs he hu hc (by positivity) hk hr' hr₃ (hgap b hb') hX hY

end Pendulum.Spherical
