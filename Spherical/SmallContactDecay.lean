module

public import Spherical.SmallAngles
public import Spherical.ContactWindow
public import Spherical.ContactAxis
public import Spherical.ContactScaling
public import Spherical.ContactDecay

/-!
# Contact damping at small physical angles

An uninterrupted segment of length comparable to N supplies exponential
damping in N β². The reflection identity for the free trace controls the
cost of smoothing this segment. Separating the physical radius gives a
bound for the full contact sum, uniformly in the observation direction.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology SparsePolynomial
open scoped RealInnerProductSpace Matrix

theorem small_sparse_arc_bound {a : ℝ} (ha : 0 < a) :
    SparseArcBound (Set.Ioo 0 (Real.pi/4)) (fun β => β^2) a := by
  obtain ⟨d,hd,H⟩ := small_arc_decay ha
  intro K hK
  have hg := gap_pos
  refine ⟨8 + 3584*K/gap,6*d/K,by positivity,by positivity,?_⟩
  intro N j β b X Y hb hs he hβ hb' hj hN hx hy
  have hp := hb.1
  have hn : 0 < N := by omega
  have hj' : 0 < j := by omega
  have hlow := fullStep_trace_lower hb hs he
  rw [fullStep_trace_reflected hb hs he,← closedPathMeasure_trace _ hb _ hs,
    Complex.ofReal_re] at hlow
  have hscale : traceScale ((↑(6*j:ℕ):ℝ)*β^2) ≤
      (8 + 3584*K/gap) * (closedPathMeasure β hb N hs).real Set.univ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    unfold traceScale
    push_cast
    have hr : 896/(gap*(6*j*β^2)) ≤ 896*K/gap * (1/(N*β^2)) := by
      field_simp
      linarith only [hN,show 0 ≤ K*j by positivity]
    refine (add_le_add le_rfl hr).trans ?_
    calc
      _ ≤ (2 + 896*K/gap * (1/(N*β^2))) + (896*K/gap + 2*(1/(N*β^2))) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have H' := H (N := 6*j) (m := 6*j) hp hβ.2.le hb' (by omega) (by omega) hx hy
  refine H'.trans (mul_le_mul hscale (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (by positivity))
  push_cast
  have hNj : 6*d/K * N ≤ 6*d*j := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    linarith only [mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 6*d)]
  linarith only [mul_le_mul_of_nonneg_right hNj (sq_nonneg β)]

theorem scaled_bound {N : ℕ} {β M : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (μ : Measure (Polygon N)) (φ : Polygon N → ℂ) (W : ℝ → Polygon N → ℝ)
    (hw : ∀ X, W β X = (polygonRadius β)^4 * W (Real.pi/3) X)
    (h : ‖∫ X, (W (Real.pi/3) X:ℂ) * φ X ∂μ‖ ≤ M) :
    ‖∫ X, (W β X:ℂ) * φ X ∂μ‖ ≤ (Real.pi/2)^4 * (β^4)⁻¹ * M := by
  simp only [hw,Complex.ofReal_mul,mul_assoc]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,← mul_assoc]
  exact mul_le_mul (radius_four_bound hb) h (norm_nonneg _) (by positivity)

/-- Damping of unit vertex tests on the two physical arcs. -/
def VertexTestsBound (h : ℝ) (κ : ℝ → ℝ) : Prop :=
  ∀ D : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
      β ∈ Set.Ioo 0 (Real.pi/4) → 0 < m → m < N →
      Tests (closedPathProbability β hb N hs he) (vertexObservable N m β h north)
        D (C * Real.exp (-c*(N*κ β)))

/-- Damping of unit vertex tests for the coincident phase. -/
def DiagonalTestsBound (h : ℝ) (κ : ℝ → ℝ) : Prop :=
  ∀ D : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
      β ∈ Set.Ioo 0 (Real.pi/4) → ∀ e : Point,
      Tests (closedPathProbability β hb N hs he)
        (fun X => Complex.exp (Complex.I *
          ↑(h * N * ⟪e.val,(markEdge β X 0).centered (polygonMean β X)⟫)))
        D (C * Real.exp (-c*(N*κ β)))

private theorem small_pair_bound {h : ℝ} {κ : ℝ → ℝ} (hv : VertexTestsBound h κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ Set.Ioo 0 (Real.pi/4) → 0 < m → m < N → ∀ e : Point,
        ‖∫ X, (pairWeight m β X : ℂ) * vertexObservable N m β h e X
          ∂closedPathProbability β hb N hs he‖ ≤ C * (β^4)⁻¹ * Real.exp (-c*(N*κ β)) := by
  obtain ⟨_,d,A,hA,HW⟩ := Poly.pair (β₀ := Real.pi/3)
  obtain ⟨C,c,hC,hc,H⟩ := hv d
  refine ⟨(Real.pi/2)^4*(A*C+1),c,by positivity,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs m β hb hβ hm hn e
  have hrot : (∫ X, (pairWeight m β X : ℂ) * vertexObservable N m β h e X
      ∂closedPathProbability β hb N hs he) =
      ∫ X, (pairWeight m β X : ℂ) * vertexObservable N m β h north X
        ∂closedPathProbability β hb N hs he := by
    rw [closedPathProbability_integral,closedPathProbability_integral]
    exact congrArg (· / _) (paired_vertex_axis m β h e hb hs)
  rw [hrot]
  let p : Params (Real.pi/3) := ⟨N,m,Real.pi/3,by omega,hn.le,by positivity,le_rfl,
    by linarith [Real.pi_pos]⟩
  have ht : Tests (closedPathProbability β hb N hs he) (vertexObservable N m β h north)
      (0+d) (C * Real.exp (-c*(N*κ β))) := by
    rw [zero_add]
    exact hN he hs m β hb hβ hm hn
  have hp := (HW p 0 _ _ (vertexObservable N m β h north).continuous _ (by positivity) ht).empty
  have hβ' := hb.1
  refine (scaled_bound hb _ _ (pairWeight m) (fun X => (contact_scaling m β X).1) hp).trans ?_
  calc
    _ = (Real.pi/2)^4*(A*C)*(β^4)⁻¹*Real.exp (-c*(N*κ β)) := by ring
    _ ≤ _ := by gcongr; linarith


private theorem small_diagonal_bound {h : ℝ} {κ : ℝ → ℝ} (hdg : DiagonalTestsBound h κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ Set.Ioo 0 (Real.pi/4) → ∀ e : Point,
        ‖diagonalContact N β h e hb hs he‖ ≤ C * (β^4)⁻¹ * Real.exp (-c*(N*κ β)) := by
  obtain ⟨_,d,A,hA,HW⟩ := Poly.diagonal (β₀ := Real.pi/3)
  obtain ⟨C,c,hC,hc,H⟩ := hdg d
  refine ⟨(Real.pi/2)^4*(A*C+1),c,by positivity,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb hβ e
  let p : Params (Real.pi/3) := ⟨N,0,Real.pi/3,by omega,Nat.zero_le _,by positivity,le_rfl,
    by linarith [Real.pi_pos]⟩
  let φ (X : Polygon N) := Complex.exp (Complex.I *
    ↑(h * N * ⟪e.val,(markEdge β X 0).centered (polygonMean β X)⟫))
  have hφ : Continuous φ := by
    unfold φ MarkEdge.centered MarkEdge.mid markEdge
    fun_prop
  have ht : Tests (closedPathProbability β hb N hs he) φ (0+d)
      (C * Real.exp (-c*(N*κ β))) := by
    rw [zero_add]
    exact hN he hs β hb hβ e
  have hp := (HW p 0 _ φ hφ _ (by positivity) ht).empty
  have hβ' := hb.1
  rw [diagonalContact,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ N by omega)))).trans ?_
  refine (scaled_bound hb _ φ diagonalWeight (fun X => (contact_scaling 0 β X).2) hp).trans ?_
  calc
    _ = (Real.pi/2)^4*(A*C)*(β^4)⁻¹*Real.exp (-c*(N*κ β)) := by ring
    _ ≤ _ := by gcongr; linarith

theorem contact_decay_of_sparse {h : ℝ} {κ : ℝ → ℝ} (hκ : ∀ β, 0 ≤ κ β)
    (hv : VertexTestsBound h κ) (hdg : DiagonalTestsBound h κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ e : Point, ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4),
        ‖contactWindow N 1 h e β‖ ≤ C * (N:ℝ) * (β^4)⁻¹ * Real.exp (-c*(N*κ β)) := by
  obtain ⟨C,c,hC,hc,H⟩ := small_pair_bound hv
  obtain ⟨D,d,hD,hd,G⟩ := small_diagonal_bound hdg
  refine ⟨C+D,min c d,by positivity,by positivity,?_⟩
  filter_upwards [H,G,eventually_ge_atTop 6] with N hN gN hs
  intro he e β hβ
  have hb : 0 < β ∧ β < Real.pi := ⟨hβ.1,by linarith [hβ.2,Real.pi_pos]⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hβ' := hb.1
  have hk := hκ β
  rw [contactWindow_eq _ _ _ hb hs he,add_mul,add_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,Complex.norm_natCast,div_le_iff₀ hp]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (C*N*(β^4)⁻¹*Real.exp (-(min c d)*(N*κ β))) ?_).trans ?_
    · intro m hm
      obtain ⟨hm,hm'⟩ := Finset.mem_Ico.mp hm
      simp only [one_apply,one_mul,vorticityValues,norm_mul,Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (hN he hs m _ hb hβ hm hm' e) hp.le).trans ?_
      rw [← mul_assoc,← mul_assoc,mul_comm (N:ℝ) C]
      gcongr
      exact min_le_left _ _
    · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
      gcongr
      exact Nat.sub_le _ _
  · refine (gN he hs _ hb hβ e).trans ?_
    have hDN := le_mul_of_one_le_right hD.le hn
    gcongr
    exact min_le_right _ _


theorem small_contact_decay {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ e : Point, ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4),
        ‖contactWindow N 1 h e β‖ ≤ C * (N:ℝ) * (β^4)⁻¹ * Real.exp (-c*(N*β^2)) := by
  apply contact_decay_of_sparse (κ := fun β => β^2) (fun _ => sq_nonneg _)
  · intro D
    obtain ⟨C,c,hC,hc,H⟩ := sparse_vertex_bound hh D (small_sparse_arc_bound (by positivity))
    refine ⟨C,c,hC,hc,?_⟩
    filter_upwards [H] with N hN
    intro he hs m β hb hβ hm hn
    simpa only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
      Tests,product] using hN he hs m β hb hβ hm hn north 0 (by rw [abs_zero]; positivity)
  · intro D
    exact sparse_diagonal_bound hh D (small_sparse_arc_bound (by positivity))

end Pendulum.Spherical
