module

public import Spherical.MaskedTests

/-!
# The finite observables under periodic masking

The same constants work for every mark. The contact polynomials
supply a fourth power of the physical radius and the midpoint
observable only requires two bounded phase factors.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter SparsePolynomial

theorem masked_walk_bounds {h : ℝ} (hh : h ≠ 0) :
    ∃ C c d K : ℝ, 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
        (k : ℕ), β ≤ Real.pi/4 → 0 < k → K*k ≤ N → β*k^2 ≤ d →
      (∀ m : ℕ, 0 < m → m < N →
        ‖∫ X, ((pairWeight m β X:ℂ) * vertexObservable N m β h north X) * maskProduct |h| k X
          ∂closedPathProbability β hb N hs he‖ ≤ C * (β^4)⁻¹ * Real.exp (-c*((N:ℝ)/k)) ∧
        ‖∫ X, midpointObservable N m β h north X * maskProduct |h| k X
          ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*((N:ℝ)/k))) ∧
      ‖∫ X, diagonalIntegrand β h north X * maskProduct |h| k X
        ∂closedPathProbability β hb N hs he‖ ≤ C * (β^4)⁻¹ * Real.exp (-c*((N:ℝ)/k)) := by
  obtain ⟨_,i,A,hA,hpair⟩ := Poly.pair (β₀ := Real.pi/3)
  obtain ⟨_,j,B,hB,hdiag⟩ := Poly.diagonal (β₀ := Real.pi/3)
  obtain ⟨C,c,d,K,hC,hc,hd,hK,H⟩ := masked_tests (i+j+2) hh
  let M := (Real.pi/2)^4*(A+B)*C+C
  have hM : C ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨M,c,d,K,hC.trans_le hM,hc,hd,hK,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb k hu hk hk' hβ
  obtain ⟨hv,hg⟩ := hN he hs β hb k hu hk hk' hβ
  let μ := closedPathProbability β hb N hs he
  have hβ' := hb.1
  have haux {L : ℝ} (hl : L ≤ A+B) :
      (Real.pi/2)^4 * (β^4)⁻¹ * (L * (C * Real.exp (-c*((N:ℝ)/k)))) ≤
      M * (β^4)⁻¹ * Real.exp (-c*((N:ℝ)/k)) := by
    have h : (Real.pi/2)^4*L*C ≤ M :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl (by positivity)) hC.le) (le_add_of_nonneg_right hC.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ (β^4)⁻¹)) (Real.exp_pos _).le)
    exact le_of_eq (by ring)
  constructor
  · intro m hm hn
    constructor
    · let p : Params (Real.pi/3) := ⟨N,m,Real.pi/3,by omega,hn.le,by positivity,le_rfl,
        by linarith [Real.pi_pos]⟩
      let φ := fun X => vertexObservable N m β h north X * maskProduct |h| k X
      have hφ : Continuous φ := by unfold φ; fun_prop
      have hp := (hpair p 0 μ φ hφ _ (by positivity) ((hv m hm hn).mono
        (by omega : 0+i ≤ i+j+2))).empty
      conv_lhs => simp only [mul_assoc]
      exact (scaled_bound hb μ φ (pairWeight m) (fun X => (contact_scaling m β X).1) hp).trans
        (haux (le_add_of_nonneg_right hB))
    · exact (masked_midpoint_test μ hn ((hv m hm hn).mono (by omega))).trans
        (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
  · let p : Params (Real.pi/3) := ⟨N,0,Real.pi/3,by omega,Nat.zero_le _,by positivity,le_rfl,
      by linarith [Real.pi_pos]⟩
    let φ := fun X : Polygon N => diagonalPhase β h X * maskProduct |h| k X
    have hφ : Continuous φ := by unfold φ; fun_prop
    have hp := (hdiag p 0 μ φ hφ _ (by positivity) (hg.mono (by omega : 0+j ≤ i+j+2))).empty
    change ‖∫ X, ((diagonalWeight β X:ℂ) * diagonalPhase β h X) * maskProduct |h| k X ∂μ‖ ≤ _
    conv_lhs => simp only [mul_assoc]
    exact (scaled_bound hb μ φ diagonalWeight (fun X => (contact_scaling 0 β X).2) hp).trans
      (haux (le_add_of_nonneg_left hA))

end Pendulum.Spherical
