module

public import Spherical.MaskedArc
public import Spherical.MaskedBlock

/-!
# The three phases with periodic cutoffs

Tests are allowed at any fixed number of vertices and may coincide.
The midpoint correction uses two of these tests, one at each mark.
For the coincident phase, start the unmarked stretch after both
endpoints of the initial edge.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Finset SparsePolynomial
open scoped RealInnerProductSpace

def diagonalPhase {N : ℕ} (β h : ℝ) (X : Polygon N) : ℂ :=
  Complex.exp (Complex.I * ↑(h*N*⟪north.val,(markEdge β X 0).centered (polygonMean β X)⟫))

@[fun_prop] theorem diagonalPhase_continuous (N : ℕ) (β h : ℝ) :
    Continuous (fun X : Polygon N => diagonalPhase β h X) := by
  unfold diagonalPhase MarkEdge.centered MarkEdge.mid markEdge
  fun_prop

private theorem polar_tests (D : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ∃ C c d K : ℝ, 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
        (k : ℕ), β ≤ Real.pi/4 → 0 < k → K*k ≤ N → β*k^2 ≤ d →
      ∀ (f : Fin N → C(Point,ℝ)) (F : Polygon N → ℂ),
        (∀ X, F X = Complex.exp (Complex.I * ↑(∑ i, f i (X i)))) →
        (∃ B : ℕ, ∃ b : ℝ, B+N/2 ≤ N ∧ fastField h β b ∧
          ∀ i : Fin N, B ≤ i.val → i.val < B+N/2 → ∀ x, f i x = b * ⟪north.val,x.val⟫) →
        Tests (closedPathProbability β hb N hs he)
          (fun X => F X * maskProduct |h| k X) D (C * Real.exp (-c*((N:ℝ)/k))) := by
  have hp := abs_pos.mpr hh
  obtain ⟨d,p,hd,hp',hgap⟩ := masked_block_decay hp (by positivity : 0 < Real.pi * |h|)
  obtain ⟨C,c,K,hC,hc,hK,H⟩ := masked_sparse_tests (h := h) hp' D
  refine ⟨C,c,d,K,hC,hc,hd,hK,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb k hu hk hk' hβ f F hF hf
  let w : Fin N → C(Point,ℂ) := fun i =>
    ⟨fun x => Complex.exp (Complex.I * ↑(f i x)),by fun_prop⟩
  have hw (i : Fin N) (x : Point) : ‖w i x‖ ≤ 1 := by simp [w,Complex.norm_exp]
  have heq (X : Polygon N) : F X = ∏ i, w i (X i) := by
    simp only [w,hF,ContinuousMap.coe_mk,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  simp_rw [heq]
  apply hN he hs β hb k hu hk hk' (fun _ hp => hgap hb.1 hu hp.1 hp.2 hk hβ) w hw
  obtain ⟨B,b,hB,hb',hf'⟩ := hf
  refine ⟨B,b,hB,hb',?_⟩
  intro i hi hi'
  ext x
  simp only [w,ContinuousMap.coe_mk,hf' i hi hi' x,phaseFun_apply,
    show ⟪north.val,x.val⟫ = height x from axis_inner 0 _]
  unfold scale
  push_cast
  congr 1
  ring

theorem masked_tests (D : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ∃ C c d K : ℝ, 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
        (k : ℕ), β ≤ Real.pi/4 → 0 < k → K*k ≤ N → β*k^2 ≤ d →
      (∀ m : ℕ, 0 < m → m < N → Tests (closedPathProbability β hb N hs he)
        (fun X => vertexObservable N m β h north X * maskProduct |h| k X)
          D (C * Real.exp (-c*((N:ℝ)/k)))) ∧
      Tests (closedPathProbability β hb N hs he)
        (fun X => diagonalPhase β h X * maskProduct |h| k X)
          D (C * Real.exp (-c*((N:ℝ)/k))) := by
  obtain ⟨C,c,d,K,hC,hc,hd,hK,H⟩ := polar_tests D hh
  refine ⟨C,c,d,K,hC,hc,hd,hK,?_⟩
  filter_upwards [H] with N hN
  intro he hs β hb k hu hk hk' hβ
  have ht := hN he hs β hb k hu hk hk' hβ
  constructor
  · intro m hm hn
    let u := coupling N m β h
    let v := coupling N (N-m) β (-h)
    let f : Fin N → C(Point,ℝ) := fun i => ⟨fun x =>
      (if i.val < m then u else v) * ⟪north.val,x.val⟫,by fun_prop⟩
    refine ht f _ ?_ ?_
    · intro X
      rw [← vertexPhase_physical _ _ _ _ _ hn.le]
      rfl
    · by_cases hm' : N ≤ 2*m
      · refine ⟨0,u,by omega,fast_field hb h hm hn.le hm',?_⟩
        intro i _ hi x
        simp only [f,ContinuousMap.coe_mk,ite_eq_left (show i.val < m by omega)]
      · have hv : fastField h β v := by
          simpa only [v,fastField,abs_neg] using fast_field hb (-h) (show 0 < N-m by omega)
            (Nat.sub_le _ _) (by omega)
        refine ⟨m,v,by omega,hv,?_⟩
        intro i hi _ x
        simp only [f,ContinuousMap.coe_mk,ite_eq_right (not_lt.mpr hi)]
  · let r := polygonRadius β
    let A (x : Point) := h * N * (r/2) * ⟪north.val,x.val⟫
    let f : Fin N → C(Point,ℝ) := fun i => ⟨fun x =>
      (if i.val = 0 then A x else 0) + (if i.val = 1 then A x else 0) +
      (-h*r) * ⟪north.val,x.val⟫,by unfold A; split_ifs <;> fun_prop⟩
    refine ht f _ ?_ ?_
    · intro X
      unfold diagonalPhase
      congr 3
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simp only [f,ContinuousMap.coe_mk,sum_add_distrib,sparse_sum_at X 0 (by omega) A,
        sparse_sum_at X 1 (by omega) A,MarkEdge.centered,inner_sub_right,polygonMean_axis,
        MarkEdge.mid,markEdge,real_inner_smul_right,inner_add_right,axisMean,← Finset.mul_sum,
        A,r]
      field_simp
      ring
    · refine ⟨2,-h*r,by omega,?_,?_⟩
      · have hp := fast_radius hb
        unfold fastField r
        rw [abs_mul,abs_neg,abs_of_pos hp.1,mul_left_comm]
        exact ⟨le_mul_of_one_le_right (abs_nonneg _) hp.2.1,
          (mul_le_mul_of_nonneg_left (hp.2.2.trans (half_le_self Real.pi_pos.le))
            (abs_nonneg _)).trans_eq (mul_comm _ _)⟩
      · intro i hi _ x
        simp [f,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]

theorem masked_midpoint_test {N m k : ℕ} {β h B : ℝ} (μ : Measure (Polygon N))
    (hn : m < N) (ht : Tests μ
      (fun X => vertexObservable N m β h north X * maskProduct |h| k X) 2 B) :
    ‖∫ X, midpointObservable N m β h north X * maskProduct |h| k X ∂μ‖ ≤ B := by
  let r := (coupling N m β h - coupling N (N-m) β (-h))/2
  let F (s : ℝ) : C(Point,ℂ) := ⟨fun x =>
    Complex.exp (Complex.I * ↑(s*⟪north.val,x.val⟫)),by fun_prop⟩
  have hF (s : ℝ) : ‖F s‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro x
    simp [F,Complex.norm_exp]
  let L : Marks N := [(⟨0,by omega⟩,F (-r)),(⟨m,hn⟩,F r)]
  have hu : ∀ p ∈ L, ‖p.2‖ ≤ 1 := by
    intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> exact hF _
  have heq (X : Polygon N) : midpointObservable N m β h north X =
      product L X * vertexObservable N m β h north X := by
    have hx : cyclePolygon N X N = cyclePolygon N X 0 := by
      simp [cyclePolygon,show 0 < N by omega]
    simp only [midpointObservable,vertexObservable,ContinuousMap.coe_mk,
      vertex_mark_correction _ _ _ _ _ _ hn.le hx]
    have hY (u : ℕ) (hu : u < N) : cyclePolygon N X u = X ⟨u,hu⟩ := by
      rw [cyclePolygon,dite_eq_left (Nat.mod_lt _ (by omega : 0 < N))]
      exact congrArg X (Fin.ext (Nat.mod_eq_of_lt hu))
    simp only [product,L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,F,
      ContinuousMap.coe_mk,hY m hn,hY 0 (by omega),← Complex.exp_add]
    unfold r
    push_cast
    congr 1
    ring
  simp_rw [heq,mul_assoc]
  exact ht L (by simp [L]) hu

end Pendulum.Spherical
