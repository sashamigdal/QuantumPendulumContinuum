module

public import Spherical.CapMask
public import Spherical.FastSparseArc

/-!
# A periodic polar cutoff

The mask is placed exactly at indices divisible by 2k. On a stretch
beginning at one of these sites the transfer matrix is a power of
a single masked block. For 1 ≤ k ≤ N the number of cutoffs is at most 2N/k.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset

def periodicMask (N : ℕ) (a : ℝ) (k : ℕ) (i : Fin N) : C(Point,ℂ) :=
  if 2*k ∣ i.val then mask a k else 1

def maskProduct {N : ℕ} (a : ℝ) (k : ℕ) (X : Polygon N) :=
  ∏ i, periodicMask N a k i (X i)

@[fun_prop] theorem maskProduct_continuous (N : ℕ) (a : ℝ) (k : ℕ) :
    Continuous (fun X : Polygon N => maskProduct a k X) := by
  unfold maskProduct
  fun_prop

theorem periodic_unit (N : ℕ) (a : ℝ) (k : ℕ) (i : Fin N) (x : Point) :
    ‖periodicMask N a k i x‖ ≤ 1 := by
  unfold periodicMask
  split
  · exact mask_unit a k x
  · simp

theorem periodic_cost {N k : ℕ} {a C : ℝ} (hk : 0 < k) (hn : k ≤ N) (hC : 0 < C)
    (h : (∫ x, ‖1 - mask a k x‖ ∂uniform) ≤ C / (k:ℝ)^3) :
    (∑ i : Fin N, ∫ x, ‖1-periodicMask N a k i x‖ ∂uniform) ≤ 2*C*N / (k:ℝ)^4 := by
  let S := univ.filter (fun i : Fin N => 2*k ∣ i.val)
  have hm (i : Fin N) (hi : i ∈ S) : k ∣ i.val :=
    dvd_trans (dvd_mul_left _ _) (mem_filter.mp hi).2
  have hcard : S.card ≤ N/k+1 := by
    rw [← card_range (N/k+1)]
    apply card_le_card_of_injOn (fun i : Fin N => i.val/k)
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
    · intro i hi j hj he
      apply Fin.ext
      exact (Nat.div_mul_cancel (hm i hi)).symm.trans
        ((congrArg (· * k) he).trans (Nat.div_mul_cancel (hm j hj)))
  have hcard' : (S.card:ℝ) * k ≤ 2*N := by
    exact_mod_cast (show S.card * k ≤ 2*N from
      (Nat.mul_le_mul_right _ hcard).trans (by rw [Nat.succ_mul]; have := Nat.div_mul_le_self N k; omega))
  rw [← sum_subset (subset_univ S) (by
    intro i _ hi
    have hn : ¬ 2*k ∣ i.val := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [periodicMask,hn])]
  refine (sum_le_card_nsmul _ _ (C / (k:ℝ)^3) ?_).trans ?_
  · intro i hi
    simpa only [periodicMask,ite_eq_left (mem_filter.mp hi).2] using h
  · rw [nsmul_eq_mul]
    field_simp
    exact hcard'

def maskedStep (a β b : ℝ) (k : ℕ) : Op :=
  vertexOp (mask a k) * physicalStep β b ^ (2*k)

private theorem aligned_word {β b a : ℝ} {k : ℕ} (hk : 0 < k) (n : ℕ)
    (L : List Op) (hl : L.length = n*(2*k))
    (hf : ∀ i : ℕ, ∀ hi : i < L.length, L[i] =
      if 2*k ∣ i then vertexOp (mask a k) * phase (2*b) else phase (2*b)) :
    matrixWord β L = maskedStep a β b k ^ n := by
  induction n generalizing L with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by simpa using hl : L.length = 0)]
    simp [matrixWord]
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    have hh : L.take (2*k) = (vertexOp (mask a k) * phase (2*b)) ::
        List.replicate (2*k-1) (phase (2*b)) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi hi'
      have hi'': i < 2*k := by rw [List.length_take] at hi; omega
      rw [List.getElem_take,hf]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getElem_cons_succ,List.getElem_replicate,ite_eq_right
          (Nat.not_dvd_of_pos_of_lt (by omega) hi'')]
    have ht : matrixWord β (L.drop (2*k)) = maskedStep a β b k ^ n := by
      apply ih _ (by rw [List.length_drop]; omega)
      intro i hi
      simp only [List.getElem_drop,hf,Nat.dvd_add_right (dvd_refl (2*k))]
    have ha := matrixWord_append β (L.take (2*k)) (L.drop (2*k))
    rw [List.take_append_drop,hh,matrixWord,physical_word,ht] at ha
    rw [ha,pow_succ',maskedStep]
    congr 1
    rw [mul_assoc,mul_assoc,← mul_assoc (phase _),← physicalStep,← pow_succ']
    rw [Nat.sub_add_cancel (by omega)]

theorem masked_word {N s k n : ℕ} {β a b : ℝ} (hk : 0 < k)
    (f : Fin N → C(Point,ℂ)) (hu : ∀ i x, ‖f i x‖ ≤ 1)
    (hs : 2*k ∣ s) (hn : s+n*(2*k) ≤ N)
    (hf : ∀ i : Fin N, s ≤ i.val → i.val < s+n*(2*k) → f i = phaseFun (2*b)) :
    ∃ X Y : Op, ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧
      walkMatrix β (List.ofFn fun i => Weight.ofC (periodicMask N a k i * f i)) =
        X * maskedStep a β b k ^ n * Y := by
  let L := List.ofFn fun i => vertexOp (periodicMask N a k i * f i)
  have hL : L.length = N := List.length_ofFn
  have hunit : ∀ A ∈ L, ‖A‖ ≤ 1 := by
    intro A hA
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    apply sparse_op_unit
    intro x
    rw [mul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (periodic_unit _ _ _ _ _)).trans (hu _ _)
  let t := n*(2*k)
  have hr : matrixWord β ((L.drop s).take t) = maskedStep a β b k ^ n := by
    apply aligned_word hk _ _ (by simp [hL,t]; omega)
    intro i hi
    rw [List.getElem_take,List.getElem_drop]
    have hi' : i < t := by rw [List.length_take] at hi; omega
    unfold L
    rw [List.getElem_ofFn,vertexOp_mul,hf _ (by simp) (by simp; unfold t at hi'; omega),
      show vertexOp (phaseFun (2*b)) = phase (2*b) from phase_matrix _]
    simp only [periodicMask,Nat.dvd_add_right hs]
    split
    · rfl
    · rw [show vertexOp 1 = 1 from Weight.matrix_one,one_mul]
  refine ⟨matrixWord β (L.take s),matrixWord β ((L.drop s).drop t),
    sparse_word_unit _ _ (fun A hA => hunit _ (List.mem_of_mem_take hA)),
    sparse_word_unit _ _ (fun A hA => hunit _ (List.mem_of_mem_drop (List.mem_of_mem_drop hA))),?_⟩
  rw [walkMatrix,List.map_ofFn]
  change matrixWord β L = _
  rw [← hr,mul_assoc,← matrixWord_append,← matrixWord_append,List.take_append_drop,List.take_append_drop]

end Pendulum.Spherical
