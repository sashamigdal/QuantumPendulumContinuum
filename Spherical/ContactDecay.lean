module

public import Spherical.SparseDecay
public import Spherical.SparsePolynomial

/-!
# Uniform exponential bounds for the physical contact terms

Apply the sparse vertex estimate before taking absolute values of the
contact integrals. The true polygon mean and coincident edge are retained.
The rate and prefactor may depend on the lower angle and on the nonzero
external field, but are independent of the mark and polygon length.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology SparsePolynomial
open scoped RealInnerProductSpace Matrix

theorem polynomialContact_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0)
    (W : {N : ℕ} → ℕ → ℝ → Polygon N → ℝ)
    (hW : Poly (β₀ := β₀) (fun p X => W p.m p.β X)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (W m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) := by
  obtain ⟨_,d,A,hA,HW⟩ := hW
  obtain ⟨C,c,hC,hc,H⟩ := sparse_vertex_decay hl hh d
  refine ⟨(A+1)*C,c,by positivity,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs m β hb hβ hm hn
  let p : Params β₀ := ⟨N,m,β,by omega,hn.le,hl,hβ,hb.2⟩
  have ht : Tests (closedPathProbability β hb N hs he) (vertexObservable N m β h north)
      (0+d) (C * Real.exp (-c*(N*(Real.pi-β)^2))) := by
    simpa only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,zero_add,
      Tests,product] using hN he hs m β hb hβ hm hn north 0 (by rw [abs_zero]; positivity)
  refine (HW p 0 _ _ (vertexObservable N m β h north).continuous _ (by positivity) ht).empty.trans ?_
  rw [← mul_assoc]
  gcongr
  linarith

theorem pairWeight_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (pairWeight m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) :=
  polynomialContact_decay hl hh @pairWeight Poly.pair

theorem leadingWeight_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (leadingWeight m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) :=
  polynomialContact_decay hl hh @leadingWeight Poly.leading

theorem incrementWeight_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (incrementWeight m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) :=
  polynomialContact_decay hl hh @incrementWeight Poly.increment

theorem curlProduct_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (curlProduct m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) :=
  polynomialContact_decay hl hh @curlProduct Poly.productCurl

theorem radialWeight_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N →
        ‖∫ X, (radialWeight m β X : ℂ) * vertexObservable N m β h north X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) :=
  polynomialContact_decay hl hh @radialWeight Poly.radial

/-- Arbitrary continuous factors at the two marked vertices, with a small
real tilt in any Cartesian direction. The two sup norms are explicit. -/
theorem endpointObservable_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N → ∀ (j : Fin 3) (z : ℝ), |z| ≤ |h|/4 →
        ∀ A F : C(Point,ℂ), ‖∫ X, endpointObservable N m β h A F X *
          Complex.exp (Complex.I * ↑(z * directionSum N (cartesian j) X))
          ∂closedPathProbability β hb N hs he‖ ≤
            ‖A‖ * ‖F‖ * (C * Real.exp (-c*(N*(Real.pi-β)^2))) := by
  obtain ⟨C,c,hC,hc,H⟩ := sparse_vertex_decay hl hh 2
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs m β hb hβ hm hn j z hz A F
  have ht : Tests (closedPathProbability β hb N hs he)
      (fun X => vertexObservable N m β h north X *
        Complex.exp (Complex.I * ↑(z * directionSum N (cartesian j) X))) 2
      (C * Real.exp (-c*(N*(Real.pi-β)^2))) := hN he hs m β hb hβ hm hn _ _ hz
  have hp : 0 < N := by omega
  have H' := ((ht.insert ⟨m%N,Nat.mod_lt _ hp⟩ F).insert ⟨0%N,Nat.mod_lt _ hp⟩ A).empty
  simpa only [endpointObservable,mul_apply,ContinuousMap.coe_mk,cyclePolygon,
    dite_eq_left (Nat.mod_lt _ hp),mul_assoc] using H'



/-- The coincident contribution has an additional factor 1/N. -/
theorem diagonalContact_decay_scaled {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → ∀ e : Point, ‖diagonalContact N β h e hb hs he‖ ≤
          (C * Real.exp (-c*(N*(Real.pi-β)^2))) / N := by
  obtain ⟨_,d,A,hA,HW⟩ := Poly.diagonal (β₀ := β₀)
  obtain ⟨C,c,hC,hc,H⟩ := sparse_diagonal_decay hl hh d
  refine ⟨(A+1)*C,c,by positivity,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb hβ e
  let p : Params β₀ := ⟨N,0,β,by omega,Nat.zero_le _,hl,hβ,hb.2⟩
  let φ (X : Polygon N) := Complex.exp (Complex.I *
    ↑(h * N * ⟪e.val,(markEdge β X 0).centered (polygonMean β X)⟫))
  have hφ : Continuous φ := by
    unfold φ MarkEdge.centered MarkEdge.mid markEdge
    fun_prop
  have ht : Tests (closedPathProbability β hb N hs he) φ (0+d)
      (C * Real.exp (-c*(N*(Real.pi-β)^2))) := by
    rw [zero_add]
    exact hN he hs β hb hβ e
  rw [diagonalContact,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (HW p 0 _ φ hφ _ (by positivity) ht).empty.trans ?_
  rw [← mul_assoc]
  gcongr
  linarith

theorem diagonalContact_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → ∀ e : Point, ‖diagonalContact N β h e hb hs he‖ ≤
          C * Real.exp (-c*(N*(Real.pi-β)^2)) := by
  obtain ⟨C,c,hC,hc,H⟩ := diagonalContact_decay_scaled hl hh
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb hβ e
  exact (hN he hs β hb hβ e).trans
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ N by omega)))

end Pendulum.Spherical
