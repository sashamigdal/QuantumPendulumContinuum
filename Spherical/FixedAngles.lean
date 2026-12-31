module

public import Spherical.ObliqueGap
public import Spherical.TraceEnvelope

/-!
# Exponential decay on compact sets of physical angles

Work with the actual step β, before the antipodal change of variables.
The marks may be adjacent. In the longer arc use eight steps twice for
Hilbert–Schmidt smoothing and apply the uniform gap to the remaining
pairs. The other arc, both marks and any other factors outside the chosen
stretch enter only through their operator norms. Evenness is needed here
only for the lower bound on the return mass in the normalized estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Set

theorem long_power {A : Op} {k N : ℕ} {c : ℝ} (hA : ‖A‖ ≤ 1)
    (hc : 0 < c) (h : ‖A^2‖ ≤ Real.exp (-c)) (hk : N ≤ 8*(k/2)) :
    ‖A^k‖ ≤ Real.exp (-(c/8)*N) := by
  have hN : (N:ℝ) ≤ 8 * ((k/2:ℕ):ℝ) := by exact_mod_cast hk
  have he : A^k = (A^2)^(k/2) * A^(k%2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (power_bound hA _)).trans
      ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)))
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hN hc.le]

/-- Any uninterrupted stretch of at least half the walk minus one step
suffices, with arbitrary contractions before and after. -/
theorem fixed_arc_decay {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {β b : ℝ} {N m : ℕ} {X Y : Op}, (0 < β ∧ β < Real.pi) → s ≤ Real.sin β → a ≤ |b| →
        72 ≤ N → N ≤ 2*(m+1) → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖diagonalTrace (X * (phase (2*b) * fullStep β)^m * Y)‖ ≤ C * Real.exp (-c*N) := by
  obtain ⟨c,hc,hg⟩ := oblique_pair_gap hs ha
  obtain ⟨M,hM,ht⟩ := oblique_smoothing hs
  refine ⟨M^2,c/8,by positivity,by positivity,?_⟩
  intro β b N m X Y h hs' hb hN hm hx hy
  obtain ⟨hh,hm'⟩ := ht h hs' b
  have hp := long_power (k := m-16) (N := N)
    (product_unit (phase_norm _).le (fullStep_norm _)) hc (hg h hs' hb) (by omega)
  rw [show m = 8 + 8 + (m-16) by omega]
  exact long_trace hx hy hh (hm'.trans_eq (Real.sqrt_sq hM.le).symm) (sq_nonneg _) hp

theorem coupling_lower {N m : ℕ} {a h β : ℝ} (hm : 0 < m) (hn : m ≤ N)
    (ha : 0 < a) (hh : a ≤ |h|) (hβ : 0 < β ∧ β < Real.pi) : a/2 ≤ |coupling N m β h| := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < β/2 by linarith [hβ.1])
    (by linarith [hβ.1,hβ.2])
  rw [coupling, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity :
    0 < 2 * Real.sin (β/2) * (m:ℝ)), le_div_iff₀ (by positivity)]
  have hm' : Real.sin (β/2) * (m:ℝ) ≤ N :=
    (mul_le_of_le_one_left (by positivity) (Real.sin_le_one _)).trans (by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_left hm' ha.le,
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]

private theorem repeated (β : ℝ) (X : Op) (n : ℕ) :
    matrixWord β (List.replicate n X) = (X * fullStep β)^n := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih => rw [List.replicate_succ, matrixWord, ih, pow_succ']

private theorem sine_floor {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ Ioo 0 Real.pi) :
    ∃ s : ℝ, 0 < s ∧ ∀ β ∈ K, s ≤ Real.sin β := by
  by_cases h : K.Nonempty
  · obtain ⟨β,hβ,hm⟩ := hk.exists_isMinOn h Real.continuous_sin.continuousOn
    exact ⟨_,Real.sin_pos_of_pos_of_lt_pi (hi hβ).1 (hi hβ).2,fun _ h' => hm h'⟩
  exact ⟨1,zero_lt_one,fun β hβ => False.elim (h ⟨β,hβ⟩)⟩

/-- An estimate for the longer uninterrupted arc controls both marked
walks. The end phases and the other arc are contractions. -/
theorem walk_arc_envelope_of_couplings {E a β h : ℝ} {N m : ℕ} (hp : 0 < β ∧ β < Real.pi)
    (hu : a ≤ |coupling N m β h|) (hv : a ≤ |coupling N (N-m) β (-h)|)
    (hN : 6 ≤ N) (hm : 0 < m) (hn : m < N)
    (hg : ∀ {b : ℝ} {j : ℕ} {X Y : Op}, a ≤ |b| → N ≤ 2*(j+1) →
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * (phase (2*b) * fullStep β)^j * Y)‖ ≤ E) :
    ‖midpointWalk N m β h‖ + ‖vertexWalk N m β h‖ ≤ 2 * E := by
  let u := coupling N m β h
  let v := coupling N (N-m) β (-h)
  let A := phase (2*u) * fullStep β
  let B := phase (2*v) * fullStep β
  have hA : ‖A‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
  have hB : ‖B‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
  have aux {i j : ℕ} (hl : N ≤ 2*(i+1) ∨ N ≤ 2*(j+1)) {X Y : Op}
      (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
      ‖diagonalTrace (X * A^i * (Y * B^j))‖ ≤ E := by
    rcases hl with h₁ | h₂
    · exact hg hu h₁ hx (product_unit hy (power_bound hB j))
    · rw [← mul_assoc]
      have hr := hg hv h₂
        (product_unit (product_unit hx (power_bound hA i)) hy) (Y := 1) norm_one.le
      rwa [mul_one] at hr
  have h₁ := midpointWeights_length N m β h hm hn
  have h₂ := vertexWeights_length N m β h hn.le
  rw [midpointWalk, vertexWalk, closedWalk_trace _ hp _ (by omega),
    closedWalk_trace _ hp _ (by omega), two_mul]
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase := funext phase_matrix
  rw [walkMatrix, walkMatrix, midpointWeights, vertexWeights, List.map_map, List.map_map, e]
  simp only [midpointFields,
    vertexFields, List.map_append, List.map_cons, List.map_replicate, matrixWord_append,
    matrixWord, repeated]
  refine add_le_add ?_ ?_
  · have hX := product_unit (phase_norm (u+v)).le (fullStep_norm β)
    exact aux (i := m-1) (j := N-m-1) (by omega) hX hX
  · simpa only [one_mul, A, B, u, v] using aux (i := m) (j := N-m)
      (by omega) (X := 1) (Y := 1) norm_one.le norm_one.le

theorem walk_arc_envelope {E a β h : ℝ} {N m : ℕ} (hp : 0 < β ∧ β < Real.pi)
    (ha : 0 < a) (hh : a ≤ |h|) (hN : 6 ≤ N) (hm : 0 < m) (hn : m < N)
    (hg : ∀ {b : ℝ} {j : ℕ} {X Y : Op}, a/2 ≤ |b| → N ≤ 2*(j+1) →
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * (phase (2*b) * fullStep β)^j * Y)‖ ≤ E) :
    ‖midpointWalk N m β h‖ + ‖vertexWalk N m β h‖ ≤ 2 * E :=
  walk_arc_envelope_of_couplings hp (coupling_lower hm hn.le ha hh hp)
    (coupling_lower (by omega) (Nat.sub_le _ _) ha (by rwa [abs_neg]) hp) hN hm hn hg

/-- At angles in any compact subset of (0,π), both unnormalized
observables decay exponentially in N uniformly in the mark and in all
fields |h| ≥ a > 0. -/
theorem fixed_angle_envelope {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ Ioo 0 Real.pi)
    {a : ℝ} (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {β h : ℝ} {N m : ℕ}, β ∈ K → a ≤ |h| →
      72 ≤ N → 0 < m → m < N →
      ‖midpointWalk N m β h‖ + ‖vertexWalk N m β h‖ ≤ C * Real.exp (-c*N) := by
  obtain ⟨s,hs,hs'⟩ := sine_floor hk hi
  obtain ⟨C,c,hC,hc,hg⟩ := fixed_arc_decay hs (half_pos ha)
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro β h N m hβ hh hN hm hn
  rw [mul_assoc]
  exact walk_arc_envelope (hi hβ) ha hh (by omega) hm hn
    fun hb hj hx hy => hg (hi hβ) (hs' β hβ) hb hN hj hx hy

/-- The same exponential estimate holds for both probability averages
with the finite return trace in the denominator. -/
theorem fixed_angle_ratio {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ Ioo 0 Real.pi)
    {a : ℝ} (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {β h : ℝ} {N m : ℕ}, β ∈ K → a ≤ |h| →
      72 ≤ N → Even N → 0 < m → m < N →
      ‖midpointWalk N m β h / midpointWalk N m β 0‖ +
        ‖vertexWalk N m β h / vertexWalk N m β 0‖ ≤ C * Real.exp (-c*N) := by
  obtain ⟨C,c,hC,hc,hg⟩ := fixed_angle_envelope hk hi ha
  refine ⟨C,c,hC,hc,?_⟩
  intro β h N m hβ hh hN he hm hn
  have h6 : 6 ≤ N := by omega
  have hw := closedWalk_ge_one β (hi hβ) N h6 he
  rw [norm_div, norm_div, midpointWalk_zero _ _ _ hm hn, vertexWalk_zero _ _ _ hm hn,
    closedWalk_norm β (hi hβ) N h6, ← add_div]
  exact (div_le_self (by positivity) hw).trans (hg hβ hh hN hm hn)

end Pendulum.Spherical
