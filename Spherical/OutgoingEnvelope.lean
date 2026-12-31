module

public import Spherical.IncrementBridge

/-!
# The two possible positions of a long smoothing arc

After removing the marked edge, take 2⌊N/32⌋ steps from the longer
arc at the end adjacent to the difference. If this is the incoming
arc, subtract the first slow endpoint. Its displacement to the other
mark supplies √(m/N), reducing the large field of size N/m to the
integrable inverse square root.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Finset

def edgeGain (N m : ℕ) : ℝ := 1+1/Real.sqrt (min ((m:ℝ)/N) (1-(m:ℝ)/N))

theorem edgeGain_one (N m : ℕ) : 1 ≤ edgeGain N m :=
  le_add_of_nonneg_right (by positivity)

theorem edgeGain_flip {N m : ℕ} (hm : 0 < m) (hn : m < N) :
    edgeGain N (N-m) = edgeGain N m := by
  have hN : 0 < N := by omega
  have hz : (N:ℝ) ≠ 0 := by positivity
  unfold edgeGain
  rw [Nat.cast_sub hn.le,sub_div,div_self hz,sub_sub_cancel,min_comm]

private theorem long_field {N m : ℕ} {a H : ℝ} (hH : 0 < H)
    (hm : 0 < m) (hn : N ≤ 2*m) (ha : |a| * (m:ℝ) ≤ H*N) : |a| ≤ 2*H := by
  have h : (N:ℝ) ≤ 2*m := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
  linarith only [ha,mul_le_mul_of_nonneg_left h hH.le]

private theorem short_field {N m : ℕ} {a b H : ℝ} (hH : 0 < H)
    (hm : 0 < m) (hn : m < N) (ha : |a| * (m:ℝ) ≤ H*N) (hb : |b| ≤ 2*H) :
    (1+|b-2*a|) * Real.sqrt ((m:ℝ)/N) ≤ (1+4*H) * edgeGain N m := by
  have hN : 0 < N := by omega
  let x := (m:ℝ)/N
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := by
    unfold x
    rw [div_lt_one (by positivity)]
    exact_mod_cast hn
  have hx'' : 0 < 1-x := by linarith
  have h₁ : |a| * x ≤ H := by
    unfold x
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h₂ : |b-2*a| ≤ 2*H+2*|a| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add hb le_rfl
  have h₃ : (1+|b-2*a|)*Real.sqrt x ≤ (1+4*H)*(1/Real.sqrt x) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_assoc,Real.mul_self_sqrt hx.le]
    linarith only [mul_le_mul_of_nonneg_right h₂ hx.le,h₁,mul_le_mul_of_nonneg_left hx'.le hH.le,hx']
  refine h₃.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1))) (by positivity))
  exact one_div_le_one_div_of_le (by change 0 < Real.sqrt (min x (1-x)); positivity)
    (Real.sqrt_le_sqrt (min_le_left _ _))

private theorem short_edge_norm {N m : ℕ} {δ a : ℝ} (hm : 0 < m) (hn : m < N)
    (hd : 0 < δ) (hu : δ ≤ Real.pi/4) (e : Point) :
    ‖shortEdge m δ a e‖ ≤ (1+N*δ^2)*Real.sqrt ((m:ℝ)/N) := by
  have hN : 0 < N := by omega
  have hx : Real.sqrt N * δ ≤ 1+N*δ^2 := by
    have h : (Real.sqrt N * δ)^2 = N*δ^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [h,sq_nonneg (Real.sqrt N * δ-1),sq_nonneg (Real.sqrt N * δ)]
  refine (short_phase_arc δ a ⟨hd,by linarith⟩ (m-1) e).trans ?_
  have h₁ : Real.sqrt ((↑(m-1 : ℕ)):ℝ) ≤ Real.sqrt m :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  refine (mul_le_mul_of_nonneg_left h₁ hd.le).trans ?_
  rw [Real.sqrt_div (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg (m:ℝ))]

private theorem long_outgoing {N m : ℕ} {δ H K R a b : ℝ}
    (hN : 64 ≤ N) (hm : N ≤ 2*m) (hn : m < N) (hH : 0 < H) (hK : 0 < K)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hg : EdgeBound N δ H R) (ha : H/2 ≤ |a|) (ha' : |a| ≤ 2*H)
    (e : Point)
    (hd : (N:ℝ) * ‖edgeDiff δ a e * physicalStep (Real.pi-δ) a ^ (2*(N/32))‖ ≤
        K * (1+N*δ^2)^2 * (1+|a|)) :
    (N:ℝ) * ‖outgoingIntegral m (Real.pi-δ) a b e e hb hs‖ ≤
      K * (1+4*H) * edgeGain N m * R := by
  let j := N/32
  let r := m-1-2*j
  let P := physicalStep (Real.pi-δ) a
  let Q := physicalStep (Real.pi-δ) b
  let D := edgeDiff δ a e * P^(2*j)
  let Y := coordOp e * Q^(N-m)
  have hr : N ≤ 3*r := by unfold r j; omega
  have hr' : m-1 = 2*j+r := by unfold r j; omega
  have hy : ‖Y‖ ≤ 1 := product_unit (coordOp_norm _) (physicalPower_unit _ _ _)
  have hR := hg.nonneg
  have hw := edgeGain_one N m
  have h₁ := (hg.arc ha hr D Y).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hy) hR)
  rw [outgoing_edge _ _ _ _ _ (by omega) hn, norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    hr',pow_add,mul_assoc _ (physicalStep _ _ ^ r),← mul_assoc (edgeDiff _ _ _),
    ← mul_assoc (_ * _ ^ (2*j))]
  change (N:ℝ) * ‖diagonalTrace (D*P^r*Y)‖ ≤ _
  have h₂ : (N:ℝ)*‖D‖ ≤ K*(1+N*δ^2)^3 * ((1+4*H)*edgeGain N m) := by
    refine hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide : 2 ≤ 3)) hK.le)
      (le_trans (show 1+|a| ≤ 1+4*H by linarith)
        (le_mul_of_one_le_right (by positivity) hw)) (by positivity) (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+N*δ^2)^3)
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h₂ hR]

private theorem short_outgoing {N m : ℕ} {δ H K R a b : ℝ}
    (hN : 64 ≤ N) (hm : 2 ≤ m) (hn : 2*m ≤ N) (hH : 0 < H) (hK : 0 < K)
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N) (hδ : 0 < δ) (hu : δ ≤ Real.pi/4)
    (hg : EdgeBound N δ H R) (ha : H/2 ≤ |b|) (ha' : |b| ≤ 2*H)
    (hshort : |a| * (m:ℝ) ≤ H*N) (e : Point)
    (hd : (N:ℝ) * ‖physicalStep (Real.pi-δ) b ^ (2*(N/32)) * edgeDiff δ a e‖ ≤
        K * (1+N*δ^2)^2 * (1+|b-2*a|)) :
    (N:ℝ) * ‖outgoingIntegral m (Real.pi-δ) a b e e hb hs -
      localEdgeIntegral m (Real.pi-δ) a b e hb hs‖ ≤
        K * (1+4*H) * edgeGain N m * R := by
  let j := N/32
  let r := N-m-2*j
  let P := physicalStep (Real.pi-δ) b
  let D := P^(2*j) * edgeDiff δ a e
  let X := shortEdge m δ a e
  have hr : N ≤ 3*r := by unfold r j; omega
  have hr' : N-m = r+2*j := by unfold r j; omega
  have hR := hg.nonneg
  have h₁ := hg.arc ha hr X D
  have hf := short_field hH (by omega : 0 < m) (by omega) hshort ha'
  have hx : ‖X‖ ≤ (1+N*δ^2)*Real.sqrt ((m:ℝ)/N) :=
    short_edge_norm (by omega) (by omega) hδ hu e
  have h₂ : ‖X‖ * ((N:ℝ)*‖D‖) ≤ K*(1+N*δ^2)^3 * ((1+4*H)*edgeGain N m) := by
    refine (mul_le_mul hx hd (by positivity) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ K*(1+N*δ^2)^3)]
  rw [outgoing_short _ _ _ _ _ hm (by omega),
    ((physical_class hb b (by omega : 6 ≤ N-m)).left _).cyclic,hr',pow_add,
    ← mul_assoc (shortEdge _ _ _ _),mul_assoc]
  change (N:ℝ) * ‖diagonalTrace (X*P^r*D)‖ ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+N*δ^2)^3)
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h₂ hR]

private theorem sum_three {N : ℕ} {B : ℝ} {f : Fin 3 → ℂ}
    (h : ∀ i, (N:ℝ) * ‖f i‖ ≤ B) :
    (N:ℝ) * ‖∑ i, f i‖ ≤ 3 * B := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg N)).trans ?_
  rw [Finset.mul_sum]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

private theorem local_estimate {N m : ℕ} {δ H R h : ℝ}
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (hm : 0 < m) (hn : m < N) (hg : EdgeBound N δ H R) (hh : H ≤ |h|) :
    let a := coupling N m (Real.pi-δ) h
    let b := coupling N (N-m) (Real.pi-δ) (-h)
    (N:ℝ) * ‖∑ i : Fin 3, localEdgeIntegral m (Real.pi-δ) a b (cartesian i) hb hs‖ ≤ R := by
  dsimp only
  rw [local_edge_sum h hb hs hm hn,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hg.vertex hm hn hh)
  have ht : 1-Real.cos δ ≤ δ^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ),sq_nonneg δ]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem outgoing_envelope {H : ℝ} (hH : 0 < H) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N m : ℕ} {δ h R : ℝ}
      (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N),
      64 ≤ N → 0 < m → m < N → 0 < δ → δ ≤ Real.pi/4 →
      |h| = H → EdgeBound N δ H R →
      let a := coupling N m (Real.pi-δ) h
      let b := coupling N (N-m) (Real.pi-δ) (-h)
      (N:ℝ) * ‖∑ i : Fin 3, outgoingIntegral m (Real.pi-δ) a b (cartesian i) (cartesian i) hb hs‖ ≤
        L * edgeGain N m * R := by
  obtain ⟨K,hK,hsmooth⟩ := edge_smoothing (2*H)
  refine ⟨3*K*(1+4*H)+1,by positivity,?_⟩
  intro N m δ h R hb hs hN hm hn hd hu hh hg a b
  have hR := hg.nonneg
  have hw := edgeGain_one N m
  have hw' := zero_le_one.trans hw
  have hj : N ≤ 64*(N/32) := by omega
  have hj' : N/32 ≤ N := by omega
  let F (i : Fin 3) := outgoingIntegral m (Real.pi-δ) a b (cartesian i) (cartesian i) hb hs
  let G (i : Fin 3) := localEdgeIntegral m (Real.pi-δ) a b (cartesian i) hb hs
  let B := K * (1+4*H) * edgeGain N m * R
  have hB : 0 ≤ B := by unfold B; positivity
  have hgain : 3*B + R ≤ (3*K*(1+4*H)+1) * edgeGain N m * R := by
    unfold B
    linarith only [le_mul_of_one_le_left hR hw]
  have ha : |a| * (m:ℝ) ≤ H*N := by rw [← hh]; exact field_length hd hu hm h
  by_cases hlong : N ≤ 2*m
  · have ha₁ : H/2 ≤ |a| := coupling_lower hm hn.le hH hh.ge hb
    have ha₂ := long_field hH hm hlong ha
    have h₁ (i : Fin 3) : (N:ℝ) * ‖F i‖ ≤ B :=
      long_outgoing hN hlong hn hH hK hb hs hg ha₁ ha₂ (cartesian i)
        (hsmooth hj hj' hd hu ha₂ (cartesian i) b).1
    exact (sum_three h₁).trans ((le_add_of_nonneg_right hR).trans hgain)
  · have hm' : 0 < N-m := by omega
    have hh' : |-h| = H := (abs_neg _).trans hh
    have hb₁ : H/2 ≤ |b| := coupling_lower hm' (Nat.sub_le _ _) hH hh'.ge hb
    have hb₂ : |b| ≤ 2*H := by
      apply long_field (N := N) hH hm' (by omega)
      rw [← hh']
      exact field_length hd hu hm' (-h)
    have h₁ (i : Fin 3) : (N:ℝ) * ‖F i - G i‖ ≤ B := by
      by_cases he : m = 1
      · subst m
        change (N:ℝ) * ‖F i - F i‖ ≤ B
        rwa [sub_self,norm_zero,mul_zero]
      · exact short_outgoing hN (by omega) (by omega) hH hK hb hs hd hu hg hb₁ hb₂ ha
          (cartesian i) (hsmooth hj hj' hd hu hb₂ (cartesian i) a).2
    have h₂ := sum_three h₁
    rw [sum_sub_distrib] at h₂
    have h₃ : (N:ℝ) * ‖∑ i, G i‖ ≤ R := local_estimate hb hs hm hn hg hh.ge
    refine le_trans (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (∑ i, F i) (∑ i, G i))
      (Nat.cast_nonneg N)) ?_
    rw [mul_add]
    exact (add_le_add h₂ h₃).trans hgain

end Pendulum.Spherical
