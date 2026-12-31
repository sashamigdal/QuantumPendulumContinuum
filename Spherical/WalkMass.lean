module

public import Spherical.Antipodal
public import Spherical.FreeTrace
public import Spherical.Geometric
public import Spherical.WalkBound

/-!
# Mass and phase bounds for finite closed walks

The odd-vertex reflection acts on the heat-regularized closed integral
after taking its return limit. At zero field the midpoint observable
has exactly the unweighted mass. For even lengths the constant harmonic
already gives unit mass, so the normalized observable is defined.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

theorem alternate_length (L : List Weight) : (alternate L).length = L.length := by
  induction L using alternate.induct with
  | case1 => rfl
  | case2 w => rfl
  | case3 w v L ih => simp [alternate, ih]

theorem closedWalk_slow_trace (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) (L : List Weight)
    (hn : 6 ≤ L.length) (he : Even L.length) :
    closedWalk (Real.pi-δ) L = diagonalTrace (walkMatrix δ (alternate L)) := by
  have h : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := by constructor <;> linarith [hd.1, hd.2]
  rw [closedWalk_trace _ h _ hn, walkMatrix, matrixWord_slow δ hd L he]
  rfl

theorem closedWalk_slow (δ : ℝ) (hd : 0 < δ ∧ δ < Real.pi) (L : List Weight)
    (hn : 6 ≤ L.length) (he : Even L.length) :
    closedWalk (Real.pi-δ) L = closedWalk δ (alternate L) := by
  rw [closedWalk_slow_trace δ hd L hn he, closedWalk_trace δ hd _ (by rwa [alternate_length])]

theorem Weight.matrix_one : (Weight.ofC 1).matrix = 1 := by
  apply matrix_ext
  intro i
  rw [← fourier_mode i, Weight.matrix_ofC, one_mul]
  rfl

theorem closedWalk_free_trace (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    closedWalk β (List.replicate N (Weight.ofC 1)) = diagonalTrace (fullStep β ^ N) := by
  rw [closedWalk_trace β h _ (by simpa), walkMatrix, List.map_replicate, Weight.matrix_one,
    matrixWord_one]

/-- The total mass as an absolutely convergent Legendre series. -/
theorem closedWalk_free (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    closedWalk β (List.replicate N (Weight.ofC 1)) =
      ((∑' l : ℕ, (2 * (l:ℝ) + 1) * p l β ^ N : ℝ) : ℂ) := by
  rw [closedWalk_free_trace β h N hn, fullStep_trace β h N hn]

theorem closedWalk_ge_one (β : ℝ) (h : 0 < β ∧ β < Real.pi) (N : ℕ)
    (hn : 6 ≤ N) (he : Even N) :
    1 ≤ (closedWalk β (List.replicate N (Weight.ofC 1))).re := by
  rw [closedWalk_free_trace β h N hn]
  exact fullStep_trace_ge_one β h N hn he

private theorem phaseFun_zero : phaseFun 0 = 1 := by
  ext x : 1
  simp [phaseFun_apply, scale]

theorem midpointWeights_zero (N m : ℕ) (β : ℝ) (hm : 0 < m) (hn : m < N) :
    midpointWeights N m β 0 = List.replicate N (Weight.ofC 1) := by
  simp only [midpointWeights, midpointFields, coupling, neg_zero, zero_mul, zero_div,
    zero_add, mul_zero, List.map_replicate, phaseFun_zero,
    ← List.replicate_succ, ← List.replicate_add]
  rw [show m - 1 + 1 + (N-m-1+1) = N by omega]

theorem midpointWalk_zero (N m : ℕ) (β : ℝ) (hm : 0 < m) (hn : m < N) :
    midpointWalk N m β 0 = closedWalk β (List.replicate N (Weight.ofC 1)) := by
  rw [midpointWalk, midpointWeights_zero N m β hm hn]

private theorem unit_phase (b : ℝ) : (Weight.ofC (phaseFun b)).supNorm = 1 := by
  have : Nonempty Point := ⟨north⟩
  change (⨆ x, ‖phaseFun b x‖) = _
  simp only [phaseFun_apply, Complex.norm_exp, scale]
  simp [Complex.div_ofNat_re]

/-- Unit-modulus vertex factors can only reduce the absolute return mass. -/
theorem midpointWalk_bound (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N) :
    ‖midpointWalk N m β h‖ ≤ (closedWalk β (List.replicate N (Weight.ofC 1))).re := by
  have hl := midpointWeights_length N m β h hm hn
  have hu : ((midpointWeights N m β h).map Weight.supNorm).prod = 1 := by
    simp [midpointWeights, List.map_map, Function.comp_def, unit_phase]
  have hw := closedWalk_bound β hb (midpointWeights N m β h) (by rwa [hl])
  rwa [hl, hu, one_mul] at hw

theorem midpointWalk_zero_ne (N m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) : midpointWalk N m β 0 ≠ 0 := by
  rw [midpointWalk_zero _ _ _ hm hn]
  intro hz
  have hh := closedWalk_ge_one β hb N hs he
  norm_num [hz] at hh

theorem midpointWalk_ratio_bound (N m : ℕ) (β h : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (hm : 0 < m) (hn : m < N) :
    ‖midpointWalk N m β h / midpointWalk N m β 0‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (midpointWalk_zero_ne N m β hb hs he hm hn)),
    midpointWalk_zero _ _ _ hm hn, closedWalk_norm β hb N hs]
  exact midpointWalk_bound N m β h hb hs hm hn

end Pendulum.Spherical
