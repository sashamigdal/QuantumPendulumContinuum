module

public import Spherical.IncrementEnergy
public import Spherical.FixedAngles
public import Spherical.ReturnLower

/-!
# Remaining arc after a marked edge

Any third of the circuit contains two smoothing subarcs and a further
subarc for the spectral gap. The estimate keeps the norms of the two
operators flanking this stretch. The return mass absorbs the small-time
singularity of the Hilbert–Schmidt bounds.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

theorem physicalStep_unit (β a : ℝ) : ‖physicalStep β a‖ ≤ 1 :=
  product_unit (phase_norm _).le (fullStep_norm _)

theorem physicalPower_unit (β a : ℝ) (m : ℕ) : ‖physicalStep β a ^ m‖ ≤ 1 :=
  power_bound (physicalStep_unit β a) m

theorem radius_unit {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4) :
    ‖(polygonRadius (Real.pi-δ):ℂ)‖ ≤ 1 := by
  have h : 1 ≤ 2 * Real.cos (δ/2) := by
    have hp : Real.cos (Real.pi/3) ≤ Real.cos (δ/2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at hp
    linarith
  rw [Complex.norm_real,Real.norm_eq_abs,polygonRadius,sub_div,Real.sin_pi_div_two_sub,
    abs_of_pos (one_div_pos.mpr (by linarith))]
  exact div_le_self zero_le_one h

theorem field_length {N m : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (hm : 0 < m) (h : ℝ) :
    |coupling N m (Real.pi-δ) h| * (m:ℝ) ≤ |h| * N := by
  have hb : 1 ≤ 2 * Real.cos (δ/2) := by
    have hp : Real.cos (Real.pi/3) ≤ Real.cos (δ/2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at hp
    linarith
  have hb' : 0 < 2 * Real.cos (δ/2) := by linarith
  rw [coupling_slow,abs_div,abs_mul,Nat.abs_cast,abs_of_pos (by positivity :
    0 < 2 * Real.cos (δ/2) * (m:ℝ)),← div_div]
  rw [div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  exact div_le_self (by positivity) hb

private theorem arc_trace_pair {A : Op} (X Y : Op) {B E : ℝ} {j k : ℕ}
    (hs : HS (A^j)) (hb : hsNorm (A^j) ≤ Real.sqrt B)
    (hp : 0 ≤ B) (hk : ‖A^k‖ ≤ E) :
    ‖diagonalTrace (X * A^(j+j+k) * Y)‖ ≤ ‖X‖ * ‖Y‖ * (B * E) := by
  have he := (norm_nonneg _).trans hk
  have hl := (hs.leftBound X).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hr : hsNorm (A^j * (A^k * Y)) ≤ Real.sqrt B * (E * ‖Y‖) :=
    (hs.rightBound _).trans (mul_le_mul hb ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [pow_add, pow_add, ← mul_assoc X, ← mul_assoc X, mul_assoc (X*A^j), mul_assoc (X*A^j),
    mul_assoc (A^j)]
  refine ((hs.left X).schwarz (hs.right (A^k*Y))).trans ?_
  refine (mul_le_mul hl hr (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  linear_combination ‖X‖ * ‖Y‖ * E * Real.sq_sqrt hp

private theorem trace_arc_aux {N r : ℕ} {δ b c : ℝ}
    (hN : 64 ≤ N) (hr : N ≤ 3*r) (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hc : 0 < c)
    (hg : ∀ k : ℕ, ‖pair δ b ^ k‖ ≤ Real.exp (-(k:ℝ)*c*δ^2)) (X Y : Op) :
    ‖diagonalTrace (X * physicalStep (Real.pi-δ) b ^ r * Y)‖ ≤
      ‖X‖ * ‖Y‖ * ((2 + 1792 / (gap * (N*δ^2))) * Real.exp (-(c/16)*(N*δ^2))) := by
  let j := N/32
  let k := r/2 - (j+j)
  have hj : 2 ≤ j := by unfold j; omega
  have hj' : (N:ℝ) ≤ 64 * j := by exact_mod_cast (show N ≤ 64*j by unfold j; omega)
  have hk' : (N:ℝ) ≤ 16 * k := by exact_mod_cast (show N ≤ 16*k by unfold k j; omega)
  have he : r = 2*(j+j+k)+r%2 := by unfold k j; omega
  obtain ⟨hs,hb⟩ := pair_smoothing_sharp δ b hd hu hj
  have hp := gap_pos
  have hn : 0 < N := by omega
  have hB : 2 + 56 / (2 * (j:ℝ) * (gap * δ^2)) ≤ 2 + 1792 / (gap * (N*δ^2)) := by
    have : 0 < j := by omega
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ gap * δ^2)]
  rw [he,pow_add,physical_even _ _ _ ⟨hd,hu⟩,mul_assoc _ (_ * _ ^ (r%2)),mul_assoc _ _ Y,
    mul_assoc (phase b * _),mul_assoc (phase b),← mul_assoc (X),← mul_assoc (X * phase b)]
  refine le_trans (arc_trace_pair _ _ hs (hb.trans (Real.sqrt_le_sqrt hB))
    (by positivity) ((hg k).trans (Real.exp_le_exp.mpr ?_ :
      Real.exp (-(k:ℝ)*c*δ^2) ≤ Real.exp (-(c/16)*(N*δ^2))))) ?_
  · linarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ c*δ^2)]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (edge_le_right (phase_norm _).le)
      ((edge_le_left (phase_norm _).le).trans (edge_le_left (physicalPower_unit _ _ _)))
      (norm_nonneg _) (norm_nonneg _)) (by positivity)

theorem edge_absorb {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u →
      (1+u)^3 * Real.exp (-d*u) ≤ K * Real.exp (-(d/2)*u) := by
  refine ⟨(1+6/d)^3,by positivity,fun u hu => ?_⟩
  have h : 1+u ≤ (1+6/d) * Real.exp (d*u/6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg d) hu]
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3)
    (Real.exp_pos (-d*u)).le
  rw [mul_pow] at h'
  simpa only [← Real.exp_natCast_mul,mul_assoc,← Real.exp_add,
    show (↑(3:ℕ):ℝ)*(d*u/6)+ -d*u= -(d/2)*u by push_cast; ring] using h'

/-- Trace estimates after reserving the marked steps. -/
structure EdgeBound (N : ℕ) (δ H R : ℝ) : Prop where
  nonneg : 0 ≤ R
  arc : ∀ {b : ℝ} {r : ℕ}, H / 2 ≤ |b| → N ≤ 3*r → ∀ X Y : Op,
    (1+N*δ^2)^3 * ‖diagonalTrace (X * physicalStep (Real.pi-δ) b ^ r * Y)‖ ≤
      ‖X‖ * ‖Y‖ * R
  vertex : ∀ {m : ℕ} {h : ℝ}, 0 < m → m < N → H ≤ |h| →
    (1+N*δ^2)^3 * ‖vertexWalk N m (Real.pi-δ) h‖ ≤ R

theorem edge_bound {H : ℝ} (hH : 0 < H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} {δ : ℝ}
      (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N),
      64 ≤ N → Even N → 0 < δ → δ ≤ Real.pi/4 →
      EdgeBound N δ H (C * Real.exp (-c*(N*δ^2)) *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ) := by
  obtain ⟨c,hc,hg⟩ := pair_pow_gap (half_pos hH)
  obtain ⟨d,hd,hv⟩ := trace_envelope hH
  let q := min (c/16) d
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨K,hK,hk⟩ := edge_absorb hq
  have hp := gap_pos
  let L := 4*(4+1792/gap)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L*K,q/2,by positivity,by positivity,?_⟩
  intro N δ hb hs hN he hδ hu
  let u := (N:ℝ) * δ^2
  let W := (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ
  have hn : 0 < N := by omega
  have ht : 0 < u := by unfold u; positivity
  have hw : (1 + 1/u) / 4 ≤ W := closedPathMeasure_lower hb hs he
  have hw' : 0 ≤ W := by exact le_trans (by positivity) hw
  have hB : 4 + 1792 / (gap*u) ≤ L*W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hL.le)
    unfold L
    field_simp
    nlinarith
  have h (s : ℝ) (hs : q ≤ s) :
      (1+u)^3 * ((4+1792/(gap*u)) * Real.exp (-s*u)) ≤
      L*K * Real.exp (-(q/2)*u) * W := by
    have h₁ : Real.exp (-s*u) ≤ Real.exp (-q*u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht.le)
    rw [mul_left_comm]
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1+u)^3 by positivity)).trans (hk u ht.le)
    exact (mul_le_mul hB h₂ (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨by change 0 ≤ _ * W; positivity,?_,?_⟩
  · intro b r hh hr X Y
    have h₁ := trace_arc_aux hN hr hδ hu hc (hg hδ hu hh) X Y
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h (c/16) (min_le_left _ _))) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by unfold u; linarith) (Real.exp_pos _).le) (by positivity)
  · intro m a hm hm' ha
    have h₁ := (le_add_of_nonneg_left (norm_nonneg _)).trans (hv (by omega : 32 ≤ N) he hm hm' hδ hu ha)
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_trans ?_ (h d (min_le_right _ _)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold traceScale u
    exact le_of_eq (by ring)

end Pendulum.Spherical
