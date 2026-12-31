module

public import Spherical.PathLimit

/-!
# Dependence of the finite traces on the physical angle

Individual spherical harmonics vary continuously with the angle under
one step. Uniform contraction extends this to strong continuity of the
step, hence to the finite words with angle-dependent phases. The trace
is measurable by summing the continuous diagonal entries.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set
open scoped InnerProductSpace

theorem legendre_continuous (l : ℕ) : Continuous (p l) := by
  simp only [show p l = fun β => leg l (Real.sin (β / 2) ^ 2) from rfl,
    leg_series, term]
  fun_prop

private theorem fullStep_basis {β : ℝ} (hb : β ∈ Ioo 0 Real.pi) (i : ℕ) :
    fullStep β (basis i) = (p i.sqrt β : ℂ) • basis i := by
  apply lp.ext
  funext j
  change fullStep β (basis i) j = (p i.sqrt β : ℂ) * basis i j
  rw [fullStep_apply _ hb]
  by_cases h : j = i
  · rw [h]
  · simp [basis, lp.single_apply_ne _ _ _ h]

theorem fullStep_strong {β : ℕ → ℝ} {b : ℝ} (hb : b ∈ Ioo 0 Real.pi)
    (ht : Tendsto β atTop (𝓝 b)) : Strong (fun n => fullStep (β n)) (fullStep b) := by
  refine Strong.of_basis zero_le_one (.of_forall fun n => fullStep_norm _) fun i => ?_
  rw [fullStep_basis hb]
  refine (((legendre_continuous i.sqrt).continuousAt.tendsto.comp ht).ofReal.smul_const
    (basis i)).congr' ?_
  filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hb)] with n hn
  exact (fullStep_basis hn i).symm

private theorem phase_word {β a : ℕ → ℝ} {b a₀ : ℝ} (hb : b ∈ Ioo 0 Real.pi)
    (ht : Tendsto β atTop (𝓝 b)) (ha : Tendsto a atTop (𝓝 a₀)) (m : ℕ) :
    Strong (fun n => matrixWord (β n) (List.replicate m (phase (a n))))
      (matrixWord b (List.replicate m (phase a₀))) := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, matrixWord]
    exact Strong.of_norm tendsto_const_nhds
  | succ k ih =>
    simp only [List.replicate_succ, matrixWord]
    exact ((Strong.of_norm (phase_continuous.continuousAt.tendsto.comp ha)).mul
      (fullStep_strong hb ht)).mul ih

private theorem strong_trace {A : Ioo (0:ℝ) Real.pi → Op}
    (h : ∀ {β : ℕ → Ioo (0:ℝ) Real.pi} {b}, Tendsto β atTop (𝓝 b) →
      Strong (fun n => A (β n)) (A b)) :
    Measurable (fun b => diagonalTrace (A b)) := by
  unfold diagonalTrace
  apply Measurable.tsum
  intro i
  apply Continuous.measurable
  rw [continuous_iff_seqContinuous]
  intro β b ht
  exact tendsto_const_nhds.inner ((h ht).point (basis i))

private theorem coupling_limit {β : ℕ → ℝ} {b : ℝ} (hb : b ∈ Ioo 0 Real.pi)
    (ht : Tendsto β atTop (𝓝 b)) (N m : ℕ) (hm : 0 < m) (h : ℝ) :
    Tendsto (fun n => coupling N m (β n) h) atTop (𝓝 (coupling N m b h)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < b/2 by linarith [hb.1])
    (show b/2 < Real.pi by linarith [hb.1,hb.2])
  unfold coupling
  exact tendsto_const_nhds.div (((Real.continuous_sin.continuousAt.tendsto.comp (ht.div_const 2)).const_mul 2).mul_const _) (by positivity)

theorem midpointWalk_measurable {N m : ℕ} (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) (h : ℝ) :
    Measurable (fun b : Ioo (0:ℝ) Real.pi => midpointWalk N m b h) := by
  have htr (b : Ioo (0:ℝ) Real.pi) := closedWalk_trace b.val b.property
    (midpointWeights N m b h) (by rwa [midpointWeights_length _ _ _ _ hm hn])
  simp only [midpointWalk, htr]
  simp only [walkMatrix, midpointWeights, List.map_map,
    show (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase from funext phase_matrix]
  apply strong_trace
  intro β b ht
  have ht' := (continuous_subtypeVal.tendsto b).comp ht
  have h₁ := coupling_limit b.property ht' N m hm h
  have h₂ := coupling_limit b.property ht' N (N-m) (by omega) (-h)
  have h₃ := (Strong.of_norm (phase_continuous.continuousAt.tendsto.comp (h₁.add h₂))).mul
    (fullStep_strong b.property ht')
  simp only [midpointFields, List.map_append, List.map_cons, List.map_replicate,
    matrixWord_append, matrixWord]
  exact (h₃.mul (phase_word b.property ht' (h₁.const_mul 2) _)).mul
    (h₃.mul (phase_word b.property ht' (h₂.const_mul 2) _))

theorem vertexWalk_measurable {N m : ℕ} (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) (h : ℝ) :
    Measurable (fun b : Ioo (0:ℝ) Real.pi => vertexWalk N m b h) := by
  have htr (b : Ioo (0:ℝ) Real.pi) := closedWalk_trace b.val b.property
    (vertexWeights N m b h) (by rwa [vertexWeights_length _ _ _ _ hn.le])
  simp only [vertexWalk, htr]
  simp only [walkMatrix, vertexWeights, List.map_map,
    show (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase from funext phase_matrix]
  apply strong_trace
  intro β b ht
  have ht' := (continuous_subtypeVal.tendsto b).comp ht
  have h₁ := coupling_limit b.property ht' N m hm h
  have h₂ := coupling_limit b.property ht' N (N-m) (by omega) (-h)
  simp only [vertexFields, List.map_append, List.map_replicate, matrixWord_append]
  exact (phase_word b.property ht' (h₁.const_mul 2) _).mul
    (phase_word b.property ht' (h₂.const_mul 2) _)

end Pendulum.Spherical
