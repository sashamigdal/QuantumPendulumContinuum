module

public import Spherical.FieldMarks
public import Spherical.DifferencePath

/-!
# The physical polar mean with two continuous endpoint factors

The endpoint functions are evaluated in physical coordinates at
vertices zero and m. Conjugating the walk at the initial mark and
moving the parity operator through the second mark gives the finite
trace for either parity of m. This also fixes the side on which the
spare steps act at odd separation.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory

private theorem field_split {N m : ℕ} {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) (he : Even N)
    (hn : m < N) (a b : ℝ) (F : Op) :
    symmetricStep (Real.pi-d) a ^ m * (F * phase (b-a)) * symmetricStep (Real.pi-d) b ^ (N-m) =
      pair d a ^ (m/2) * (if evenMark m then secondFieldMark true F (a-b)
        else oddJoin d a b (secondFieldMark false F (a-b))) * pair d b ^ ((N-m)/2) := by
  have hn' := Nat.even_iff.mp he
  by_cases h : m%2 = 0
  · simp only [evenMark,h,decide_true,ite_true,secondFieldMark,secondPhaseArg,neg_sub]
    rw [← symmetric_square _ a hd,← symmetric_square _ b hd,← pow_mul,← pow_mul,
      show 2*(m/2)=m by omega,show 2*((N-m)/2)=N-m by omega]
  · have hd' : 0 < d ∧ d < Real.pi := ⟨hd.1,by linarith [Real.pi_pos,hd.2]⟩
    have hh : symmetricStep (Real.pi-d) a ^ m =
        pair d a ^ (m/2) * (vertexForward d a * parity) := by
      rw [← symmetric_parity _ _ hd',← symmetric_square _ _ hd,← pow_mul,← pow_succ,
        show 2*(m/2)+1=m by omega]
    have hh' : symmetricStep (Real.pi-d) b ^ (N-m) =
        symmetricStep (Real.pi-d) b * pair d b ^ ((N-m)/2) := by
      rw [← symmetric_square _ _ hd,← pow_mul,← pow_succ',show 2*((N-m)/2)+1=N-m by omega]
    have hp : parity * phase (a-b) * vertexForward d (-b) =
        phase (b-a) * symmetricStep (Real.pi-d) b := by
      rw [parity_phase,neg_sub,mul_assoc,symmetric_parity _ _ hd',vertexForward,vertexForward,
        ← mul_assoc parity,← mul_assoc parity,parity_phase,neg_neg,mul_assoc _ parity,
        parity_commute _ hd',← mul_assoc (phase b) (fullStep d),mul_assoc _ parity,
        parity_phase,← mul_assoc (phase b * fullStep d)]
    rw [hh,hh',show evenMark m = false by simp [evenMark,h],← mul_assoc]
    simp only [Bool.false_eq_true, ite_false,secondFieldMark,secondPhaseArg,oddJoin]
    congr 1
    simp only [mul_assoc] at hp ⊢
    rw [← hp]

private theorem two_marks {N m : ℕ} (β a b : ℝ) (A F : C(Point,ℂ)) (hm : 2 ≤ m) :
    physicalThree N m β a b (vertexOp A) (vertexOp 1) (vertexOp F) =
      vertexOp A * (physicalStep β a ^ m * vertexOp F * physicalStep β b ^ (N-m)) := by
  rw [physicalThree,show vertexOp 1 = 1 from Weight.matrix_one,one_mul]
  have e : physicalStep β a ^ m = physicalStep β a * (physicalStep β a * physicalStep β a ^ (m-2)) := by
    rw [← pow_succ',← pow_succ',show m-2+1+1=m by omega]
  rw [e]
  simp only [mul_assoc]

private theorem marked_trace {N m : ℕ} (d a b : ℝ) (A F : C(Point,ℂ))
    (hd : 0 < d ∧ d ≤ Real.pi/4) (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) :
    diagonalTrace (physicalThree N m (Real.pi-d) a b (vertexOp A) (vertexOp 1) (vertexOp F)) =
      fieldMarkedTrace (evenMark m) (vertexOp F) (vertexOp A) N m d a b 0 := by
  let W := physicalStep (Real.pi-d) a ^ m * vertexOp F * physicalStep (Real.pi-d) b ^ (N-m)
  have hh : TraceClass W := by
    have h := three_class (Real.pi-d) a b
      (source_angle ⟨hd.1,by linarith [Real.pi_pos,hd.2]⟩) hs 1 1 F hm hn
    rwa [two_marks _ _ _ _ _ hm, show vertexOp 1 = 1 from Weight.matrix_one,one_mul] at h
  have hq : diagonalTrace (vertexOp A * W) = diagonalTrace (rephase a a (W * vertexOp A)) := by
    rw [hh.cyclic,rephase,mul_assoc (phase (-a)),((hh.right _).right _).cyclic,
      mul_assoc _ (phase a),phase_cancel,mul_one]
  rw [two_marks _ _ _ _ _ hm,hq,rephase_mul a b,rephase_vertex,← vertexOp_phase]
  have hw : rephase a b W = symmetricStep (Real.pi-d) a ^ m * (vertexOp F * phase (b-a)) *
      symmetricStep (Real.pi-d) b ^ (N-m) := by
    unfold W
    rw [rephase_mul a b,rephase_power,rephase_mul a a,rephase_power,
      rephase_vertex,vertexOp_phase]
  rw [hw,field_split hd he hn,fieldMarkedTrace,add_zero,add_zero]
  have align (k : Bool) :
      (if k then secondFieldMark true (vertexOp F) (a-b)
       else oddJoin d a b (secondFieldMark false (vertexOp F) (a-b))) =
      (if k then secondFieldMark k (vertexOp F) (a-b)
       else oddJoin d a b (secondFieldMark k (vertexOp F) (a-b))) := by
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [align]

/-- A and F are arbitrary continuous functions of the initial and
second physical directions, respectively. -/
def endpointObservable (N m : ℕ) (β h : ℝ) (A F : C(Point,ℂ)) : C(Polygon N,ℂ) :=
  ⟨fun X => A (cyclePolygon N X 0) * F (cyclePolygon N X m),by fun_prop⟩ *
    vertexObservable N m β h north

theorem endpoint_source_trace {N m : ℕ} (β h : ℝ) (A F : C(Point,ℂ))
    (hb : 0 < β ∧ β < Real.pi) (hd : Real.pi-β ≤ Real.pi/4)
    (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) (c : ℝ) :
    sourceIntegral β hb N hs (endpointObservable N m β h A F) north (c:ℂ) =
      fieldMarkedTrace (evenMark m) (vertexOp F) (vertexOp A) N m (Real.pi-β)
        (coupling N m β h) (coupling N (N-m) β (-h)) c := by
  let a := coupling N m β h
  let b := coupling N (N-m) β (-h)
  have hq := marked_trace (Real.pi-β) (a+c) (b+c) A F ⟨sub_pos.mpr hb.2,hd⟩ he hs hm hn
  rw [sub_sub_cancel,← three_integral _ _ _ hb hs _ _ _ hm hn] at hq
  simp only [one_apply,mul_one,vertexPhase_shift,fieldMarkedTrace,add_zero,
    add_sub_add_right_eq_sub] at hq
  rw [sourceIntegral_joint,← closedPathMeasure_integral,fieldMarkedTrace]
  refine Eq.trans ?_ hq
  unfold a b
  rw [vertexPhase_physical _ _ _ _ _ hn.le]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [endpointObservable,mul_apply,ContinuousMap.coe_mk]
  ring

theorem axisMean_endpoint_trace {N m : ℕ} (β h : ℝ) (A F : C(Point,ℂ))
    (hb : 0 < β ∧ β < Real.pi) (hd : Real.pi-β ≤ Real.pi/4)
    (he : Even N) (hs : 6 ≤ N) (hm : 2 ≤ m) (hn : m < N) :
    (∫ X, (axisMean N β north X:ℂ) * endpointObservable N m β h A F X ∂closedPathMeasure β hb N hs) =
      (polygonRadius β:ℂ) / (Complex.I*N) *
        deriv (fieldMarkedTrace (evenMark m) (vertexOp F) (vertexOp A) N m (Real.pi-β)
          (coupling N m β h) (coupling N (N-m) β (-h))) 0 := by
  rw [axisMean_source,← funext (endpoint_source_trace β h A F hb hd he hs hm hn)]
  have ht := sourceIntegral_hasDerivAt β hb N hs (endpointObservable N m β h A F) north ((0:ℝ):ℂ)
  rw [ht.comp_ofReal.deriv]
  simpa only [Complex.ofReal_zero] using congrArg ((polygonRadius β:ℂ) / (Complex.I*N) * ·) ht.deriv

def endpointMeanHeatTrace (even : Bool) (x ξ h : ℝ) (A F : C(Point,ℂ)) : ℂ :=
  ((1/2:ℝ):ℂ) / Complex.I * fieldMarkedResponse even (vertexOp F) (vertexOp A)
    (h/(2*x)) (-h/(2*(1-x))) (ξ^2*x) (ξ^2*(1-x))

/-- The projected physical mean in the presence of both endpoint
functions, before and after division by the return mass. -/
theorem axisMean_endpoint_limit
    {N m : ℕ → ℕ} {β h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}
    (A F : C(Point,ℂ)) (hb : ∀ n, 0 < β n ∧ β n < Real.pi)
    (h6 : ∀ n, 6 ≤ N n) (he : ∀ n, Even (N n)) (hN : Tendsto N atTop atTop)
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * (Real.pi - β n)) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) north X : ℂ) *
        endpointObservable (N n) (m n) (β n) (h n) A F X
        ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (endpointMeanHeatTrace even x ξ h₀ A F)) ∧
    Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) north X : ℂ) *
        endpointObservable (N n) (m n) (β n) (h n) A F X
        ∂closedPathProbability (β n) (hb n) (N n) (h6 n) (he n))
      atTop (𝓝 (endpointMeanHeatTrace even x ξ h₀ A F / heatTrace calculus rotor x ξ 0)) := by
  have hi := marks_interior hN hx hy hm
  have hy' := sub_pos.mpr hy
  have hm' := complement_fraction hN (hi.mono fun _ h => h.2.le) hm
  obtain ⟨hd,_,ht⟩ := arc_scaling hN hx hξ hm hs
  have hu := (arc_scaling hN hy' hξ hm' hs).2.2
  have h₁ := physical_field_limit hN hx hm hd hh
  have h₂ := physical_field_limit (m := N-m) hN hy' hm' hd hh.neg
  have hp : ∀ᶠ n in atTop, 0 < Real.pi - β n := .of_forall fun n => sub_pos.mpr (hb n).2
  have hv := fieldMarkedTrace_deriv_limit even (vertexOp F) (vertexOp A)
    (by positivity) (by positivity) hd hp h₁ h₂ ht hu
  have hv' := ((physical_radius_limit hd).ofReal.div_const Complex.I).mul hv
  have hf : Tendsto (fun n => (N n:ℂ) * ∫ X, (axisMean (N n) (β n) north X : ℂ) *
        endpointObservable (N n) (m n) (β n) (h n) A F X
        ∂closedPathMeasure (β n) (hb n) (N n) (h6 n))
      atTop (𝓝 (endpointMeanHeatTrace even x ξ h₀ A F)) := by
    refine hv'.congr' ?_
    filter_upwards [hi,hpar,hd.eventually_le_const (by positivity : 0 < Real.pi/4),
      (pairs_grow (by positivity) hd ht).eventually (eventually_ge_atTop 1)] with n hn hpar' hu' htwo
    rw [axisMean_endpoint_trace _ _ A F (hb n) hu' (he n) (h6 n)
      (by omega) hn.2,hpar',← mul_assoc]
    congr 1
    have hh : (N n:ℂ) ≠ 0 := by exact_mod_cast (show N n ≠ 0 from by have := h6 n; omega)
    field_simp
  have hw := vertex_normalization hN (.of_forall he) hx hy hξ hm hs
  refine ⟨hf, (hf.div hw (heatTrace_ne_zero rotor rotor_zero hx hy hξ)).congr' ?_⟩
  filter_upwards [hi] with n hn
  rw [Pi.div_apply, closedPathProbability_integral, sub_sub_cancel, vertexWalk_zero _ _ _ hn.1 hn.2,
    mul_div_assoc]

end Pendulum.Spherical
