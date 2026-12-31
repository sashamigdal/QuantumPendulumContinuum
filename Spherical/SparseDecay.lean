module

public import Spherical.SparseWord
public import Spherical.SparseRotation
public import Spherical.Contact

/-!
# Exponential damping with a bounded number of extra vertex factors

The long arc may carry a common transverse tilt. Its resulting field
still has magnitude bounded below, so the damping constants work for all
directions and for every choice of tilt in the stated interval.
For a coincident mark, the two endpoint phases can both be omitted from
the chosen half-walk. The mean in the centered phase supplies the field
at all other vertices.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace

/-- The trace estimate used in the extraction, with its angular domain
and exponential rate left free. The test P selects the allowed fields
as a function of the physical turning angle. -/
def SparseArcTest (U : Set ℝ) (κ : ℝ → ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ {K : ℝ}, 0 < K → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N j : ℕ} {β b : ℝ} {X Y : Op} (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N),
      Even N → β ∈ U → P β b → 12 ≤ j → (N : ℝ) ≤ K * j →
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖diagonalTrace (X * physicalStep β b ^ (6*j) * Y)‖ ≤
        C * (closedPathMeasure β hb N hs).real Set.univ * Real.exp (-c * (N * κ β))

/-- A fixed field on any half-walk suffices. At the other sites the
phase may be an arbitrary continuous function of the vertex. -/
theorem sparse_phase_bound_of_test {U : Set ℝ} {κ : ℝ → ℝ} {P : ℝ → ℝ → Prop} (D : ℕ)
    (hgap : SparseArcTest U κ P) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi), β ∈ U →
      ∀ (f : Fin N → C(Point,ℝ)) (F : Polygon N → ℂ),
        (∀ X, F X = Complex.exp (Complex.I * ↑(∑ i, f i (X i)))) →
        (∃ B : ℕ, ∃ b : ℝ, ∃ u : Point, B + N/2 ≤ N ∧ P β b ∧
          ∀ i : Fin N, B ≤ i.val → i.val < B + N/2 →
            ∀ x : Point, f i x = b * ⟪u.val,x.val⟫) →
        ∀ L : List (Fin N × C(Point,ℂ)), L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod * F X ∂closedPathProbability β hb N hs he‖ ≤
            C * Real.exp (-c*(N*κ β)) := by
  obtain ⟨K,hK,hsize⟩ := sparse_block_size D
  obtain ⟨C,c,hC,hc,harc⟩ := hgap hK
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hsize] with N hN
  obtain ⟨j,hj,hr,ht⟩ := hN
  intro he hs β hb hβ f F hF hfield L hL hunit
  obtain ⟨B,b,u,hB,hb',hf⟩ := hfield
  obtain ⟨k,hk,hk',hfree⟩ := sparse_block_free (B := B) L hL ht
  let w : Fin N → C(Point,ℂ) := fun i => ⟨fun x =>
    sparseFactors i L x * Complex.exp (Complex.I * ↑(f i x)),by fun_prop⟩
  have hw (i : Fin N) (x : Point) : ‖w i x‖ ≤ 1 := by
    simpa [w,norm_mul,Complex.norm_exp] using sparseFactors_unit L hunit i x
  have hprod (X : Polygon N) : (L.map fun p => p.2 (X p.1)).prod * F X =
      ∏ i, w i (X i) := by
    simp only [w,ContinuousMap.coe_mk,prod_mul_distrib,sparseFactors_product,hF,
      Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  obtain ⟨g,hg,hpolar,hrot⟩ := sparse_rotation (b := b) hb hs he u w hw
  have hp (i : Fin N) (hi : k ≤ i.val) (hi' : i.val < k + 6*j) : g i = phaseFun (2*b) := by
    refine hpolar i (fun x => ?_)
    simp only [w,ContinuousMap.coe_mk,sparseFactors_eq_one L i (hfree i hi hi'),
      one_apply,one_mul,hf i (by omega) (by omega) x]
  obtain ⟨X,Y,hX,hY,hword⟩ := sparse_word β b g hg (by omega : k + 6*j ≤ N) hp
  simp_rw [hprod]
  rw [hrot,closedPathProbability_integral,closedPathMeasure_product,
    closedWalk_trace β hb _ (by simpa),hword,norm_div,← closedPathMeasure_mass β hb N hs,
    Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg]
  apply (div_le_iff₀ (zero_lt_one.trans_le (closedPathMeasure_ge_one β hb N hs he))).mpr
  rw [mul_right_comm]
  exact harc hb hs he hβ hb' hj hr hX hY

/-- A uniform lower bound on the field suffices for the Gaussian rate. -/
def SparseArcBound (U : Set ℝ) (κ : ℝ → ℝ) (a : ℝ) : Prop :=
  SparseArcTest U κ (fun _ b => a ≤ |b|)

/-- A fixed field on any half-walk suffices. At the other sites the
phase may be an arbitrary continuous function of the vertex. -/
theorem sparse_phase_bound {U : Set ℝ} {κ : ℝ → ℝ} {a : ℝ} (D : ℕ)
    (hgap : SparseArcBound U κ a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi), β ∈ U →
      ∀ (f : Fin N → C(Point,ℝ)) (F : Polygon N → ℂ),
        (∀ X, F X = Complex.exp (Complex.I * ↑(∑ i, f i (X i)))) →
        (∃ B : ℕ, ∃ b : ℝ, ∃ u : Point, B + N/2 ≤ N ∧ a ≤ |b| ∧
          ∀ i : Fin N, B ≤ i.val → i.val < B + N/2 →
            ∀ x : Point, f i x = b * ⟪u.val,x.val⟫) →
        ∀ L : List (Fin N × C(Point,ℂ)), L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod * F X ∂closedPathProbability β hb N hs he‖ ≤
            C * Real.exp (-c*(N*κ β)) :=
  sparse_phase_bound_of_test (P := fun _ b => a ≤ |b|) D hgap

/-- Uniform in the mark and in the source direction. The extra factors
can include the two marked vertices or be repeated at any one site. -/
theorem sparse_vertex_bound {U : Set ℝ} {κ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (D : ℕ)
    (harc : SparseArcBound U κ (|h|/4)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ U → 0 < m → m < N → ∀ (e : Point) (z : ℝ), |z| ≤ |h|/4 →
        ∀ L : List (Fin N × C(Point,ℂ)), L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod * (vertexObservable N m β h north X *
            Complex.exp (Complex.I * ↑(z * directionSum N e X)))
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*κ β)) := by
  have hpos := abs_pos.mpr hh
  obtain ⟨C,c,hC,hc,H⟩ := sparse_phase_bound D harc
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with N hN
  intro he hs m β hb hβ hm hn e z hz
  let u := coupling N m β h
  let v := coupling N (N-m) β (-h)
  let f : Fin N → C(Point,ℝ) := fun i => ⟨fun x =>
    (if i.val < m then u else v) * ⟪north.val,x.val⟫ + z * ⟪e.val,x.val⟫,by fun_prop⟩
  refine hN he hs β hb hβ f _ ?_ ?_
  · intro X
    rw [← vertexPhase_physical _ _ _ _ _ hn.le]
    simp only [f,u,v,vertexPhase,ContinuousMap.coe_mk,sum_add_distrib,← Finset.mul_sum,
      directionSum,← Complex.exp_add,Complex.ofReal_add,mul_add]
  · by_cases hm' : N/2 ≤ m
    · have hlow : |h|/2 ≤ |u| := coupling_lower hm hn.le hpos le_rfl hb
      obtain ⟨b,w,hb',hw⟩ := sparse_axis e u z
      refine ⟨0,b,w,by omega,by linarith only [hz,hb',hlow],?_⟩
      intro i _ hi x
      simp only [f,ContinuousMap.coe_mk,ite_eq_left (show i.val < m by omega),hw]
    · have hlow : |h|/2 ≤ |v| :=
        coupling_lower (by omega) (Nat.sub_le _ _) hpos (by rw [abs_neg]) hb
      obtain ⟨b,w,hb',hw⟩ := sparse_axis e v z
      refine ⟨m,b,w,by omega,by linarith only [hz,hb',hlow],?_⟩
      intro i hi _ x
      simp only [f,ContinuousMap.coe_mk,ite_eq_right (not_lt.mpr hi),hw]

theorem sparse_sum_at {N : ℕ} (X : Polygon N) (j : ℕ) (hj : j < N)
    (F : Point → ℝ) :
    (∑ i : Fin N, if i.val = j then F (X i) else 0) = F (cyclePolygon N X j) := by
  have he (i : Fin N) : i.val = j ↔ i = ⟨j,hj⟩ := by simp [Fin.ext_iff]
  rw [Finset.sum_eq_single_of_mem (⟨j,hj⟩ : Fin N) (mem_univ _) (by
    intro i _ hi; simp [he,hi])]
  simp [cyclePolygon,Nat.mod_eq_of_lt hj,hj]

/-- The projected centered midpoint at the coincident mark, including
both endpoint contributions and the mean of all physical vertices. -/
theorem sparse_diagonal_bound {U : Set ℝ} {κ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (D : ℕ)
    (harc : SparseArcBound U κ (|h|/2)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ∈ U → ∀ (e : Point) (L : List (Fin N × C(Point,ℂ))),
          L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod *
            Complex.exp (Complex.I * ↑(h * N * ⟪e.val, (markEdge β X 0).centered (polygonMean β X)⟫))
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*κ β)) := by
  have hpos := abs_pos.mpr hh
  obtain ⟨C,c,hC,hc,H⟩ := sparse_phase_bound D harc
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
    · have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < β/2 by linarith [hb.1])
        (by linarith [hb.1,hb.2])
      have hr : 1/2 ≤ r := by
        unfold r polygonRadius
        rw [le_div_iff₀ (by positivity)]
        linarith only [Real.sin_le_one (β/2)]
      rw [abs_mul,abs_neg,abs_of_pos (show 0 < r by linarith)]
      linarith only [mul_le_mul_of_nonneg_left hr hpos.le]
    · intro i hi _ x
      simp [f,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]

theorem sparse_vertex_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) (D : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → 0 < m → m < N → ∀ (e : Point) (z : ℝ), |z| ≤ |h|/4 →
        ∀ L : List (Fin N × C(Point,ℂ)), L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod * (vertexObservable N m β h north X *
            Complex.exp (Complex.I * ↑(z * directionSum N e X)))
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) := by
  have hp := abs_pos.mpr hh
  exact sparse_vertex_bound (U := Set.Ici β₀) (κ := fun β => (Real.pi-β)^2) hh D
    (fun hK => sparse_arc_decay hl (by positivity) hK)

theorem sparse_diagonal_decay {β₀ h : ℝ} (hl : 0 < β₀) (hh : h ≠ 0) (D : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β₀ ≤ β → ∀ (e : Point) (L : List (Fin N × C(Point,ℂ))),
          L.length ≤ D → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
          ‖∫ X, (L.map (fun p => p.2 (X p.1))).prod *
            Complex.exp (Complex.I * ↑(h * N * ⟪e.val, (markEdge β X 0).centered (polygonMean β X)⟫))
            ∂closedPathProbability β hb N hs he‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) := by
  have hp := abs_pos.mpr hh
  exact sparse_diagonal_bound (U := Set.Ici β₀) (κ := fun β => (Real.pi-β)^2) hh D
    (fun hK => sparse_arc_decay hl (by positivity) hK)

end Pendulum.Spherical
