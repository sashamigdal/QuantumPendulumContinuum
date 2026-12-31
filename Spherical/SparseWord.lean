module

public import Spherical.SparseArc

/-!
# Extracting an unmarked stretch

Each extra insertion occupies at most one site. Among D+1 disjoint
pieces in a half-walk, at least one therefore has no insertion.
Insertions at the same vertex are multiplied before passing to the
operator word, so collisions between their indices are allowed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Finset MeasureTheory

theorem sparse_block_size (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 12 ≤ j ∧
      (N:ℝ) ≤ K*j ∧ (D+1)*(6*j) ≤ N/2 := by
  let k := 12*(D+1)
  have hk : 0 < k := by unfold k; omega
  refine ⟨((2*k:ℕ):ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (12*k)] with N hn
  let j := N/k
  have hj : 12 ≤ j := (Nat.le_div_iff_mul_le hk).mpr hn
  refine ⟨j,hj,?_,?_⟩
  · have h : N < j*k+k := Nat.lt_div_mul_add hk
    have h' : k ≤ j*k := Nat.le_mul_of_pos_left _ (by omega)
    have hN : N ≤ 2*k*j := by
      rw [mul_assoc, mul_comm k j]
      omega
    exact_mod_cast hN
  · have h : j*k ≤ N := Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact le_trans (by unfold k; exact le_of_eq (by ring)) h

theorem sparse_block_free {D N t B : ℕ} (L : List (Fin N × C(Point,ℂ)))
    (hL : L.length ≤ D) (ht : (D+1)*t ≤ N/2) :
    ∃ k : ℕ, B ≤ k ∧ k + t ≤ B + N/2 ∧
      ∀ i : Fin N, k ≤ i.val → i.val < k + t → ∀ p ∈ L, i ≠ p.1 := by
  let blocks := L.map (fun p => (p.1.val - B) / t)
  have hc : blocks.toFinset.card < (range (D+1)).card := by
    rw [card_range]
    refine (List.toFinset_card_le blocks).trans_lt ?_
    simpa [blocks] using Nat.lt_succ_of_le hL
  obtain ⟨r,hr,hr'⟩ := exists_mem_notMem_of_card_lt_card hc
  have h := (Nat.mul_le_mul_right t (mem_range.mp hr)).trans ht
  rw [Nat.succ_mul] at h
  refine ⟨B+r*t,by omega,by omega,?_⟩
  intro i hi hi' p hp he
  subst i
  apply hr'
  rw [List.mem_toFinset,List.mem_map]
  exact ⟨p,hp,Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩

/-- Collect all insertions at the given vertex into one multiplier. -/
def sparseFactors {N : ℕ} (i : Fin N) : List (Fin N × C(Point,ℂ)) → C(Point,ℂ)
  | [] => 1
  | (j,f) :: L => (if i = j then f else 1) * sparseFactors i L

theorem sparseFactors_product {N : ℕ} (L : List (Fin N × C(Point,ℂ))) (X : Polygon N) :
    (∏ i, sparseFactors i L (X i)) = (L.map fun p => p.2 (X p.1)).prod := by
  induction L with
  | nil => simp [sparseFactors]
  | cons p L ih =>
    obtain ⟨j,f⟩ := p
    simp only [sparseFactors,mul_apply,prod_mul_distrib,ih,List.map_cons,List.prod_cons]
    rw [prod_eq_single_of_mem j (mem_univ _) (by intro i _ hi; simp [hi])]
    simp

theorem sparseFactors_unit {N : ℕ} (L : List (Fin N × C(Point,ℂ)))
    (hL : ∀ p ∈ L, ‖p.2‖ ≤ 1) (i : Fin N) (x : Point) : ‖sparseFactors i L x‖ ≤ 1 := by
  induction L with
  | nil => simp [sparseFactors]
  | cons p L ih =>
    obtain ⟨j,f⟩ := p
    rw [sparseFactors,mul_apply,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (ih (fun p hp => hL p (by simp [hp])))
    split
    · exact (f.norm_coe_le_norm x).trans (hL (j,f) (by simp))
    · simp

theorem sparseFactors_eq_one {N : ℕ} (L : List (Fin N × C(Point,ℂ))) (i : Fin N)
    (h : ∀ p ∈ L, i ≠ p.1) : sparseFactors i L = 1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨j,f⟩ := p
    rw [sparseFactors,ite_eq_right (show i ≠ j from h _ (List.mem_cons_self)),
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp)),one_mul]

theorem sparse_op_unit {f : C(Point,ℂ)} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖vertexOp f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih g =>
    change ‖(Weight.ofC f).matrix (fourier (includeC g))‖ ≤ _
    rw [Weight.matrix_ofC]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖transformC _‖^2 ≤ _
    rw [transformC_norm_sq,transformC_norm_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((g.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    filter_upwards with x
    rw [mul_apply, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf x)) _

theorem sparse_word_unit (β : ℝ) (L : List Op) (hu : ∀ X ∈ L, ‖X‖ ≤ 1) :
    ‖matrixWord β L‖ ≤ 1 := by
  induction L with
  | nil => simp [matrixWord]
  | cons X L ih =>
    rw [matrixWord]
    exact product_unit (product_unit (hu _ List.mem_cons_self) (fullStep_norm _))
      (ih (fun Y hY => hu Y (List.mem_cons_of_mem _ hY)))

theorem sparse_word {N k t : ℕ} (β b : ℝ) (f : Fin N → C(Point,ℂ))
    (hu : ∀ i x, ‖f i x‖ ≤ 1) (hk : k+t ≤ N)
    (h : ∀ i : Fin N, k ≤ i.val → i.val < k+t → f i = phaseFun (2*b)) :
    ∃ X Y : Op, ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧
      walkMatrix β (List.ofFn fun i => Weight.ofC (f i)) = X * physicalStep β b ^ t * Y := by
  let L := List.ofFn fun i => vertexOp (f i)
  have hL : L.length = N := List.length_ofFn
  have hunit : ∀ A ∈ L, ‖A‖ ≤ 1 := by
    intro A hA
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    exact sparse_op_unit (hu i)
  have hr : (L.drop k).take t = List.replicate t (phase (2*b)) := by
    apply List.ext_getElem (by simp [hL]; omega)
    intro i hi hi'
    rw [List.getElem_take,List.getElem_drop,List.getElem_replicate]
    simp only [List.length_replicate] at hi'
    unfold L
    rw [List.getElem_ofFn,h _ (by simp) (by simpa),show vertexOp (phaseFun (2*b)) =
      phase (2*b) from phase_matrix _]
  refine ⟨matrixWord β (L.take k),matrixWord β ((L.drop k).drop t),
    sparse_word_unit _ _ (fun A hA => hunit _ (List.mem_of_mem_take hA)),
    sparse_word_unit _ _ (fun A hA => hunit _ (List.mem_of_mem_drop (List.mem_of_mem_drop hA))),?_⟩
  rw [walkMatrix,List.map_ofFn]
  change matrixWord β L = _
  rw [← physical_word,← hr,mul_assoc,← matrixWord_append,← matrixWord_append,
    List.take_append_drop,List.take_append_drop]

end Pendulum.Spherical
