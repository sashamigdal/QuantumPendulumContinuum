module

public import Spherical.IncrementTrace
public import Spherical.CurlLimit

/-!
# A uniform bound for the product of the two curls

Antisymmetry at each marked edge gives one factor of δ. Removing
the marked edges still leaves at least a third of the circuit for
the trace estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset

private def curlEdge (δ a : ℝ) (e f : Point) : Op :=
  coordOp e * edgeDiff δ a f - coordOp f * edgeDiff δ a e

private theorem curlEdge_factor {m : ℕ} (hm : 2 ≤ m) (δ a : ℝ) (e f : Point) :
    wedgeArc m (Real.pi-δ) a (coordFun e) (coordFun f) =
      curlEdge δ a e f * physicalStep (Real.pi-δ) a ^ (m-1) := by
  rw [wedgeArc_eq,curlEdge,sub_mul,show m-1 = (m-2)+1 by omega,pow_succ']
  simp only [symArc,edgeDiff,mul_assoc]

private theorem curlEdge_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ Real.pi/4)
    (a : ℝ) (e f : Point) : ‖curlEdge δ a e f‖ ≤ 2*δ := by
  have h (x : Point) : ‖edgeDiff δ a x‖ ≤ δ := by
    have H := short_phase_arc δ a ⟨hd,by linarith⟩ 1 x
    simpa only [edgeDiff,pow_one,neg_one_smul,sub_neg_eq_add,Nat.cast_one,Real.sqrt_one,
      mul_one,add_comm] using H
  rw [curlEdge,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((edge_le_left (coordOp_norm _)).trans (h _))
    ((edge_le_left (coordOp_norm _)).trans (h _)))

private theorem curlEdge_trace {N m : ℕ} {δ a b H R : ℝ}
    (hN : 64 ≤ N) (hm : 5 ≤ m) (hn : 5 ≤ N-m)
    (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (hg : EdgeBound N δ H R)
    (ha : H/2 ≤ |a|) (hb : H/2 ≤ |b|) (e f : Point) :
    (N:ℝ) * ‖form (wedgeArc m (Real.pi-δ) a (coordFun e) (coordFun f))
      (wedgeArc (N-m) (Real.pi-δ) b (coordFun e) (coordFun f))‖ ≤ 4*R := by
  let A := curlEdge δ a e f
  let B := curlEdge δ b e f
  let P := physicalStep (Real.pi-δ) a ^ (m-1)
  let Q := physicalStep (Real.pi-δ) b ^ (N-m-1)
  have hA : ‖A‖ ≤ 2*δ := curlEdge_bound hd hu _ _ _
  have hB : ‖B‖ ≤ 2*δ := curlEdge_bound hd hu _ _ _
  have hP : ‖P‖ ≤ 1 := physicalPower_unit _ _ _
  have hQ : ‖Q‖ ≤ 1 := physicalPower_unit _ _ _
  rw [curlEdge_factor (by omega),curlEdge_factor (by omega)]
  change (N:ℝ) * ‖diagonalTrace (A*P*(B*Q))‖ ≤ _
  have hR := hg.nonneg
  have h : (1+N*δ^2)^3 * ‖diagonalTrace (A*P*(B*Q))‖ ≤ 2*δ * (2*δ) * R := by
    by_cases hm' : N ≤ 2*m
    · exact (hg.arc ha (by omega : N ≤ 3*(m-1)) A (B*Q)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hA ((edge_le_right hQ).trans hB)
          (norm_nonneg _) (by positivity)) hR)
    · have ht := hg.arc hb (by omega : N ≤ 3*(N-m-1)) (A*P*B) 1
      rw [mul_one,norm_one,mul_one,mul_assoc (A*P)] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul ((edge_le_right hP).trans hA) hB (norm_nonneg _) (by positivity))) hR)
  have ht : (N:ℝ)*δ^2 ≤ (1+N*δ^2)^3 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ^2)
  linarith only [h,mul_le_mul_of_nonneg_right ht (norm_nonneg (diagonalTrace (A*P*(B*Q))))]

theorem curl_envelope {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N m : ℕ} {δ : ℝ}
      (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N),
      64 ≤ N → Even N → 5 ≤ m → 5 ≤ N-m → 0 < δ → δ ≤ Real.pi/4 →
      (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (curlProduct m (Real.pi-δ))‖ ≤
        C * Real.exp (-c*(N*δ^2)) * (1+1/Real.sqrt (min ((m:ℝ)/N) (1-(m:ℝ)/N))) *
          (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  have hH := abs_pos.mpr hh
  obtain ⟨C,c,hC,hc,hg⟩ := edge_bound hH
  refine ⟨12*C,c,by positivity,hc,?_⟩
  intro N m δ hb hs hN he hm hn hd hu
  let β := Real.pi-δ
  let μ := closedPathMeasure β hb N hs
  let a := coupling N m β h
  let b := coupling N (N-m) β (-h)
  let R := C * Real.exp (-c*(N*δ^2)) * μ.real Set.univ
  have hg' : EdgeBound N δ |h| R := hg hb hs hN he hd hu
  have ha : |h|/2 ≤ |a| := coupling_lower (by omega) (by omega) hH le_rfl hb
  have hb' : |h|/2 ≤ |b| := coupling_lower (by omega) (by omega) hH (by rw [abs_neg]) hb
  let F (i : Fin 3) (X : Polygon N) :=
    angularMomentum 0 i X * angularMomentum m i X * vertexPhase N m a b north X
  have hi (i : Fin 3) : Integrable (F i) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold F angularMomentum wedgeValue; fun_prop)
      (.of_compactSpace _)
  have h (i : Fin 3) : (N:ℝ) * ‖∫ X, F i X ∂μ‖ ≤ 4*R := by
    unfold F angularMomentum μ
    rw [wedge_integral _ _ _ _ _ _ _ _ _ hm hn]
    exact curlEdge_trace hN hm hn hd hu hg' ha hb' _ _
  rw [weightedVertex,← vertexPhase_physical _ _ _ _ _ (by omega : m ≤ N)]
  simp_rw [curlProduct_eq,mul_assoc ((polygonRadius (Real.pi-δ):ℂ)^4),sum_mul]
  change (N:ℝ) * ‖∫ X, (polygonRadius β:ℂ)^4 * ∑ i, F i X ∂μ‖ ≤ _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),norm_mul,norm_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (radius_unit hd hu))).trans (norm_sum_le _ _))
    (Nat.cast_nonneg _)) ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr := hg'.nonneg
  let w := 1/Real.sqrt (min ((m:ℝ)/N) (1-(m:ℝ)/N))
  have hw : 0 ≤ w := by unfold w; positivity
  change ((3:ℕ):ℝ) * (4*R) ≤ 12*C * Real.exp _ * (1+w) * μ.real Set.univ
  apply le_trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hw : 1 ≤ 1+w))
  unfold R
  push_cast
  exact le_of_eq (by ring)

end Pendulum.Spherical
