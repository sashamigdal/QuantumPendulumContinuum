module

public import Spherical.SmallContactDecay

/-!
# From many-step damping to an uninterrupted stretch

For a field of size comparable to the inverse angular step, use four
portions for smoothing and retain two portions for damping. The finite
return mass cancels the small-angle singularity from the two smoothing
factors. The longer of the physical arcs supplies the two field bounds.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace

theorem fast_radius {β : ℝ} (hb : 0 < β ∧ β < Real.pi) :
    0 < polygonRadius β ∧ 1 ≤ β * polygonRadius β ∧ β * polygonRadius β ≤ Real.pi/2 := by
  have hβ := hb.1
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < β/2) (by linarith [hb.2])
  unfold polygonRadius
  rw [← mul_div_assoc,mul_one]
  refine ⟨by positivity,(le_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [Real.sin_le (by positivity : 0 ≤ β/2)]
  · have h := Real.mul_le_sin (show 0 ≤ β/2 by linarith)
      (show β/2 ≤ Real.pi/2 by linarith [hb.2])
    linarith only [(div_le_iff₀ Real.pi_pos).mp (show β/Real.pi ≤ Real.sin (β/2) by
      convert h using 1; ring)]

theorem fast_field {β : ℝ} (hb : 0 < β ∧ β < Real.pi) (h : ℝ)
    {N m : ℕ} (hm : 0 < m) (hn : m ≤ N) (hl : N ≤ 2*m) :
    |h| ≤ β * |coupling N m β h| ∧ β * |coupling N m β h| ≤ Real.pi * |h| := by
  have hp := fast_radius hb
  have he : coupling N m β h = h * polygonRadius β * ((N:ℝ)/m) := by
    rw [coupling,polygonRadius]
    ring
  have hz : 1 ≤ (N:ℝ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have hz' : (N:ℝ)/m ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hl)
  rw [he,abs_mul,abs_mul,abs_of_pos hp.1,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/m),
    ← mul_assoc,mul_left_comm]
  constructor
  · exact (le_mul_of_one_le_right (abs_nonneg h) hp.2.1).trans
      (le_mul_of_one_le_right (by have := hp.1; have := hb.1; positivity) hz)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hp.2.2 (abs_nonneg _)) hz'
      (by positivity) (by positivity)).trans_eq (by ring)

def fastField (h β b : ℝ) : Prop :=
  |h| ≤ β * |b| ∧ β * |b| ≤ Real.pi * |h|

theorem fast_sparse_arc_of_bound {h C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hpow : ∀ {β b : ℝ}, 0 < β → β ≤ Real.pi/4 → fastField h β b → ∀ j : ℕ,
      ‖(phase (2*b) * fullStep β)^j‖ ≤ C * Real.exp (-c*(j*Real.sqrt β))) :
    SparseArcTest (Set.Ioo 0 (Real.pi/4)) Real.sqrt (fastField h) := by
  intro K hK
  have hg := gap_pos
  refine ⟨(8+112*K/gap)*C,2*c/K,by positivity,by positivity,?_⟩
  intro N j β b X Y hb hs he hβ hb' hj hN hx hy
  have hp := hb.1
  have hn : 0 < N := by omega
  have hj' : 0 < j := by omega
  let W := (closedPathMeasure β hb N hs).real Set.univ
  have hlow := fullStep_trace_lower hb hs he
  rw [fullStep_trace_reflected hb hs he,← closedPathMeasure_trace _ hb _ hs,
    Complex.ofReal_re] at hlow
  have hw : 0 ≤ W := measureReal_nonneg
  have hscale : 2 + 56 / (↑(2*j:ℕ) * (gap * β^2)) ≤ (8+112*K/gap)*W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    push_cast
    have hr : 56/(2*j*(gap*β^2)) ≤ 28*K/gap * (1/(N*β^2)) := by
      field_simp
      linarith only [hN]
    refine (add_le_add le_rfl hr).trans ?_
    calc
      _ ≤ (2 + 28*K/gap * (1/(N*β^2))) + (28*K/gap + 2*(1/(N*β^2))) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  obtain ⟨hh,hnorm⟩ := small_angle_smoothing hp hβ.2.le (phase_norm (2*b)).le
    (by omega : 4 ≤ 2*j)
  rw [show 6*j = 2*j+2*j+2*j by omega]
  refine (long_trace hx hy hh (hnorm.trans (Real.sqrt_le_sqrt hscale))
    (by positivity) (hpow hp hβ.2.le hb' (2*j))).trans ?_
  rw [← mul_assoc,mul_right_comm _ W C]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  have hjN : 2*c/K * N ≤ 2*c*j := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    linarith only [mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2*c)]
  linarith only [mul_le_mul_of_nonneg_right hjN (Real.sqrt_nonneg β)]

theorem fast_vertex_bound {h : ℝ} (D : ℕ)
    (harc : SparseArcTest (Set.Ioo 0 (Real.pi/4)) Real.sqrt (fastField h)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ Set.Ioo 0 (Real.pi/4) → 0 < m → m < N →
        ∀ L : List (Fin N × C(Point,ℂ)), L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod * vertexObservable N m β h north X
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*Real.sqrt β)) := by
  obtain ⟨C,c,hC,hc,H⟩ := sparse_phase_bound_of_test D harc
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs m β hb hβ hm hn
  let u := coupling N m β h
  let v := coupling N (N-m) β (-h)
  let f : Fin N → C(Point,ℝ) := fun i => ⟨fun x =>
    (if i.val < m then u else v) * ⟪north.val,x.val⟫,by fun_prop⟩
  refine hN he hs β hb hβ f _ ?_ ?_
  · intro X
    rw [← vertexPhase_physical _ _ _ _ _ hn.le]
    rfl
  · by_cases hm' : N ≤ 2*m
    · refine ⟨0,u,north,by omega,fast_field hb h hm hn.le hm',?_⟩
      intro i _ hi x
      simp only [f,ContinuousMap.coe_mk,ite_eq_left (show i.val < m by omega)]
    · have hv : fastField h β v := by
        simpa only [v,fastField,abs_neg] using fast_field hb (-h) (show 0 < N-m by omega)
          (Nat.sub_le _ _) (by omega)
      refine ⟨m,v,north,by omega,hv,?_⟩
      intro i hi _ x
      simp only [f,ContinuousMap.coe_mk,ite_eq_right (not_lt.mpr hi)]

theorem fast_diagonal_bound {h : ℝ} (D : ℕ)
    (harc : SparseArcTest (Set.Ioo 0 (Real.pi/4)) Real.sqrt (fastField h)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ Set.Ioo 0 (Real.pi/4) → ∀ (e : Point) (L : List (Fin N × C(Point,ℂ))),
          L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod *
            Complex.exp (Complex.I * ↑(h * N * ⟪e.val, (markEdge β X 0).centered (polygonMean β X)⟫))
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*Real.sqrt β)) := by
  obtain ⟨C,c,hC,hc,H⟩ := sparse_phase_bound_of_test D harc
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb hβ e
  let r := polygonRadius β
  let A (x : Point) := h * N * (r/2) * ⟪e.val,x.val⟫
  let f : Fin N → C(Point,ℝ) := fun i => ⟨fun x =>
    (if i.val = 0 then A x else 0) + (if i.val = 1 then A x else 0) +
    (-h*r) * ⟪e.val,x.val⟫,by unfold A; split_ifs <;> fun_prop⟩
  refine hN he hs β hb hβ f _ ?_ ?_
  · intro X
    congr 3
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [f,ContinuousMap.coe_mk,sum_add_distrib,sparse_sum_at X 0 (by omega) A,
      sparse_sum_at X 1 (by omega) A,MarkEdge.centered,inner_sub_right,polygonMean_axis,
      MarkEdge.mid,markEdge,real_inner_smul_right,inner_add_right,axisMean,← Finset.mul_sum,
      A,r]
    field_simp
    ring
  · refine ⟨2,-h*r,e,by omega,?_,?_⟩
    · have hp := fast_radius hb
      unfold fastField r
      rw [abs_mul,abs_neg,abs_of_pos hp.1,mul_left_comm]
      exact ⟨le_mul_of_one_le_right (abs_nonneg _) hp.2.1,
        (mul_le_mul_of_nonneg_left (hp.2.2.trans (half_le_self Real.pi_pos.le))
          (abs_nonneg _)).trans_eq (mul_comm _ _)⟩
    · intro i hi _ x
      simp [f,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]

theorem fast_contact_of_arc {h : ℝ}
    (harc : SparseArcTest (Set.Ioo 0 (Real.pi/4)) Real.sqrt (fastField h)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ e : Point, ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4),
        ‖contactWindow N 1 h e β‖ ≤ C * (N:ℝ) * (β^4)⁻¹ * Real.exp (-c*(N*Real.sqrt β)) :=
  contact_decay_of_sparse Real.sqrt_nonneg (fun D => fast_vertex_bound D harc)
    (fun D => fast_diagonal_bound D harc)

private theorem midpoint_long {h β E : ℝ} {N m : ℕ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (hm : 0 < m) (hn : m < N)
    (hg : ∀ {a : ℝ} {r : ℕ} {X Y : Op}, fastField h β a → N ≤ 2*(r+1) →
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖diagonalTrace (X * physicalStep β a ^ r * Y)‖ ≤ E) :
    ‖midpointWalk N m β h‖ ≤ E := by
  let a := coupling N m β h
  let b := coupling N (N-m) β (-h)
  let X := phase (a+b) * fullStep β
  let P := physicalStep β a
  let Q := physicalStep β b
  have hx : ‖X‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
  have hp : ‖P‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
  have hq : ‖Q‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
  have hl := midpointWeights_length N m β h hm hn
  have e : (Weight.matrix ∘ fun b => Weight.ofC (phaseFun b)) = phase := funext phase_matrix
  rw [midpointWalk,closedWalk_trace _ hb _ (by omega),walkMatrix,midpointWeights,List.map_map,e]
  simp only [midpointFields,List.map_append,List.map_cons,List.map_replicate,matrixWord_append,
    matrixWord,physical_word]
  change ‖diagonalTrace (X * P^(m-1) * (X * Q^(N-m-1)))‖ ≤ _
  by_cases hlong : N ≤ 2*m
  · exact hg (fast_field hb _ hm hn.le hlong) (by omega : N ≤ 2*(m-1+1)) hx
      (product_unit hx (power_bound hq _))
  ·
    have hv : fastField h β b := by
      simpa only [b,fastField,abs_neg] using fast_field hb (-h) (show 0 < N-m by omega)
        (Nat.sub_le _ _) (by omega)
    rw [← mul_assoc]
    have H := hg hv (by omega : N ≤ 2*(N-m-1+1))
      (product_unit (product_unit hx (power_bound hp (m-1))) hx) (Y := 1) norm_one.le
    rwa [mul_one] at H

theorem fast_bulk_of_arc {h : ℝ}
    (harc : SparseArcTest (Set.Ioo 0 (Real.pi/4)) Real.sqrt (fastField h)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4),
        ‖physicalBulk N h β‖ ≤ C * Real.exp (-c*(N*Real.sqrt β)) := by
  obtain ⟨C,c,hC,hc,H⟩ := harc (by norm_num : (0:ℝ) < 48)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_ge_atTop 288] with N hN
  intro he β hβ
  have hb : 0 < β ∧ β < Real.pi := ⟨hβ.1,by linarith [hβ.2,Real.pi_pos]⟩
  have hs : 6 ≤ N := by omega
  have hn : 0 < N := by omega
  let j := N/24
  have hj : 12 ≤ j := by unfold j; omega
  have hj' : (N:ℝ) ≤ 48*j := by exact_mod_cast (show N ≤ 48*j by unfold j; omega)
  let W := (closedPathMeasure β hb N hs).real Set.univ
  have hw : 0 < W := zero_lt_one.trans_le (closedPathMeasure_ge_one β hb N hs he)
  rw [physicalBulk,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (C * Real.exp (-c*(N*Real.sqrt β))) ?_).trans ?_
  · intro m hm
    obtain ⟨hm,hm'⟩ := mem_Ico.mp hm
    rw [norm_div,midpointWalk_zero _ _ _ hm hm',← closedPathMeasure_mass _ hb _ hs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,div_le_iff₀ hw,mul_right_comm]
    apply midpoint_long hb hs hm hm'
    intro a r X Y ha hr hx hy
    have hp : ‖physicalStep β a‖ ≤ 1 := product_unit (phase_norm _).le (fullStep_norm _)
    have hr' : r = 6*j+(r-6*j) := by unfold j; omega
    rw [hr',pow_add,← mul_assoc X,mul_assoc (_ * _ ^ _)]
    exact H hb hs he hβ ha hj hj' hx (product_unit (power_bound hp _) hy)
  · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
    gcongr
    exact Nat.sub_le _ _

end Pendulum.Spherical
