module

public import Spherical.ContactMask
public import Spherical.MaskedWalk
public import Spherical.CapArea
public import Spherical.PeriodicScale

/-!
# Tiny-angle estimates for the full numerator and denominator

Insert a polar mask at regularly spaced vertices. The masked expectations
are small because of repeated contraction. The integral of the discarded
part is controlled by cap area and the rotation-invariant majorant for each
physical contact.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

private theorem discard_mask {N : ℕ} {μ : Measure (Polygon N)} [IsFiniteMeasure μ]
    {F G : Polygon N → ℂ} {P Q : ℝ} (hF : Continuous F) (hG : Continuous G)
    (he : ‖∫ X, F X * (1-G X) ∂μ‖ ≤ P) (hm : ‖∫ X, F X * G X ∂μ‖ ≤ Q) :
    ‖∫ X, F X ∂μ‖ ≤ P + Q := by
  have h₁ : Integrable (fun X => F X * (1-G X)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h₂ : Integrable (fun X => F X * G X) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h₃ := (norm_add_le _ _).trans (add_le_add he hm)
  rw [← integral_add h₁ h₂] at h₃
  simpa only [mul_sub,mul_one,sub_add_cancel] using h₃

private theorem tiny_assemble {N : ℕ} {β h A : ℝ} (he : Even N) (hs : 6 ≤ N)
    (hb : 0 < β ∧ β < Real.pi) (hA : 0 ≤ A)
    (hpair : ∀ m, 0 < m → m < N →
      ‖∫ X, (pairWeight m β X:ℂ) * vertexObservable N m β h north X
        ∂closedPathProbability β hb N hs he‖ ≤ A*N)
    (hdiag : ‖∫ X, diagonalIntegrand β h north X
      ∂closedPathProbability β hb N hs he‖ ≤ A*N)
    (hmid : ∀ m, 0 < m → m < N →
      ‖∫ X, midpointObservable N m β h north X ∂closedPathProbability β hb N hs he‖ ≤ A) :
    (∀ e : Point, ‖contactWindow N 1 h e β‖ ≤ 2*A*(N:ℝ)^2) ∧ ‖physicalBulk N h β‖ ≤ 2*A := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  constructor
  · intro e
    rw [contactWindow_axis h e hb hs he,contactWindow_eq _ _ _ hb hs he,
      show 2*A*(N:ℝ)^2 = A*N^2 + A*N^2 by ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div,Complex.norm_natCast,div_le_iff₀ hN]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A*N^2) ?_).trans ?_)
      · intro m hmem
        obtain ⟨hm,hn⟩ := Finset.mem_Ico.mp hmem
        simp only [one_apply,one_mul,vorticityValues,norm_mul,Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (hpair m hm hn) hN.le).trans_eq (by ring)
      · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
        gcongr
        exact Nat.sub_le _ _
    · rw [diagonalContact,norm_mul,norm_inv,Complex.norm_natCast]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans ?_
      exact hdiag.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA)
  · rw [physicalBulk,norm_div,Complex.norm_natCast,div_le_iff₀ hN]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ A ?_).trans ?_)
    · intro m hmem
      obtain ⟨hm,hn⟩ := Finset.mem_Ico.mp hmem
      rw [← midpointObservable_probability N m β h north hb he hs hm hn]
      exact hmid m hm hn
    · rw [nsmul_eq_mul,Nat.card_Ico,mul_comm]
      gcongr
      · linarith
      · exact Nat.sub_le _ _

private theorem tiny_fixed {N k : ℕ} {β h B C : ℝ} (he : Even N) (hs : 6 ≤ N)
    (hb : 0 < β ∧ β < Real.pi) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcost : (∑ i, ∫ x, ‖1-periodicMask N |h| k i x‖ ∂uniform) ≤ B)
    (herr : (∀ m, 0 < m → m < N → ‖∫ X, ((pairWeight m β X:ℂ)*vertexObservable N m β h north X) *
          (1-maskProduct |h| k X) ∂closedPathProbability β hb N hs he‖ ≤ C*N*B) ∧
        ‖∫ X, diagonalIntegrand β h north X * (1-maskProduct |h| k X)
          ∂closedPathProbability β hb N hs he‖ ≤ C*N*B)
    (hpair : ∀ m, 0 < m → m < N →
      ‖∫ X, ((pairWeight m β X:ℂ) * vertexObservable N m β h north X) * maskProduct |h| k X
        ∂closedPathProbability β hb N hs he‖ ≤ B)
    (hdiag : ‖∫ X, diagonalIntegrand β h north X * maskProduct |h| k X
      ∂closedPathProbability β hb N hs he‖ ≤ B)
    (hmid : ∀ m, 0 < m → m < N →
      ‖∫ X, midpointObservable N m β h north X * maskProduct |h| k X
        ∂closedPathProbability β hb N hs he‖ ≤ B) :
    (∀ e : Point, ‖contactWindow N 1 h e β‖ ≤ 2*((C+2)*B)*(N:ℝ)^2) ∧
      ‖physicalBulk N h β‖ ≤ 2*((C+2)*B) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpt : C*N*B + B ≤ (C+2)*B*N := by
    linarith only [hB,mul_le_mul_of_nonneg_left h1 hB]
  have hc := maskProduct_continuous N |h| k
  refine tiny_assemble he hs hb (by positivity) ?_ ?_ ?_
  · intro m hm hn
    exact (discard_mask (by fun_prop) hc (herr.1 m hm hn) (hpair m hm hn)).trans hpt
  · exact (discard_mask (by fun_prop) hc herr.2 hdiag).trans hpt
  · intro m hm hn
    have hr := unit_mask_error hb hs he (midpointObservable N m β h north)
      (fun X => by simp [midpointObservable,Complex.norm_exp]) _ (periodic_unit N |h| k)
    refine (discard_mask (by fun_prop) hc (hr.trans hcost) (hmid m hm hn)).trans ?_
    linarith only [mul_nonneg hC hB]


/-- The powers include the cost of the discarded caps. Only the
lower endpoint of this interval depends on R. -/
theorem tiny_walk_bounds {ε R h : ℝ} (hε : 0 < ε) (he' : ε < 1) (hR : 2 ≤ R)
    (hh : h ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ β ∈ Set.Ioo (0:ℝ) (Real.pi/4),
      (N:ℝ)^(-R) ≤ β → β ≤ (N:ℝ)^(-2+2*ε) →
      (∀ e : Point, ‖contactWindow N 1 h e β‖ ≤ C*N^(-1+4*ε)) ∧
        ‖physicalBulk N h β‖ ≤ C*N^(-3+4*ε) := by
  obtain ⟨C,c,d,K,hC,hc,hd,hK,H⟩ := masked_walk_bounds hh
  obtain ⟨B,hB,P⟩ := periodic_scale hε he' hR hc hd hK
  obtain ⟨D,hD,J⟩ := contact_mask_error
  obtain ⟨A,hA,L⟩ := cap_area (abs_pos.mpr hh)
  let E := (C+2*A)*B
  have hE : 0 < E := by unfold E; positivity
  refine ⟨2*(D+2)*E,by positivity,?_⟩
  filter_upwards [H,P,J,eventually_ge_atTop 6] with N hN pN jN hs
  intro he β hβ hl hu
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < β ∧ β < Real.pi := ⟨hβ.1,by linarith [hβ.2,Real.pi_pos]⟩
  obtain ⟨k,hk,hkN,hk',hβk,ha,hb',hc'⟩ := pN β hb.1 hl hu
  obtain ⟨ht,hdg⟩ := hN he hs β hb k hβ.2.le hk hk' hβk
  let X := (N:ℝ)^(-3+4*ε)
  have hx : 0 < X := by unfold X; positivity
  have hm : (∑ i, ∫ x, ‖1-periodicMask N |h| k i x‖ ∂uniform) ≤ E*X := by
    refine (periodic_cost hk hkN hA (L k hk)).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*A)).trans ?_
    change 2*A*(B*X) ≤ (C+2*A)*B*X
    linarith only [show 0 ≤ C*B*X by positivity]
  have ht₁ : C * (β^4)⁻¹ * Real.exp (-c*((N:ℝ)/k)) ≤ E*X := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb' hC.le).trans ?_
    change C*(B*X) ≤ (C+2*A)*B*X
    linarith only [show 0 ≤ A*B*X by positivity]
  have ht₂ : C * Real.exp (-c*((N:ℝ)/k)) ≤ E*X := by
    refine (mul_le_mul_of_nonneg_left hc' hC.le).trans ?_
    change C*(B*X) ≤ (C+2*A)*B*X
    linarith only [show 0 ≤ A*B*X by positivity]
  have hj := jN he hs β hb hβ.2.le north h _ (periodic_unit N |h| k)
  have heq := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D*N)
  have h₁ := tiny_fixed he hs hb (h := h) (mul_nonneg hE.le hx.le) hD.le hm
    ⟨fun m h₀ h₁ => (hj.1 m h₀ h₁).trans heq,hj.2.trans heq⟩
    (fun m h₀ h₁ => (ht m h₀ h₁).1.trans ht₁) (hdg.trans ht₁)
    (fun m h₀ h₁ => (ht m h₀ h₁).2.trans ht₂)
  have hx' : (N:ℝ)^(-1+4*ε) = X*(N:ℝ)^2 := by
    rw [show -1+4*ε = (-3+4*ε) + (2:ℕ) by push_cast; ring,
      Real.rpow_add hn,Real.rpow_natCast]
  constructor
  · intro e
    rw [hx']
    exact (h₁.1 e).trans_eq (by ring)
  · exact h₁.2.trans_eq (by unfold X; ring)

end Pendulum.Spherical
