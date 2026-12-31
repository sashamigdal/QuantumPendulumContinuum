module

public import Spherical.ContactGrowth

/-!
# Cost of vertex masks under the closed polygon probability

For any continuous rotation-invariant weight, inserting a function at
a single vertex factors its integral exactly. Apply this to the positive
majorant for each contact and telescope the product of the masks. This
retains the linear growth bound while gaining the area of each cutoff.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology TangentFrame ContactMoment
open scoped RealInnerProductSpace Matrix

theorem weighted_marginal {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) {F : Polygon N → ℝ} (hc : Continuous F)
    (hr : ∀ g X, F (rotatePath N g X) = F X) (i : Fin N) (f : C(Point,ℝ)) :
    (∫ X, F X * f (X i) ∂closedPathProbability β hb N hs he) =
      (∫ X, F X ∂closedPathProbability β hb N hs he) * ∫ x, f x ∂uniform := by
  let μ := closedPathProbability β hb N hs he
  let G : Frame → Polygon N → ℝ := fun g X => F X * f (act g (X i))
  have hG : Continuous (Function.uncurry G) :=
    (hc.comp continuous_snd).mul (f.continuous.comp (act_continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
  have hswap := integral_integral_swap (μ := rotations Space) (ν := μ) (f := G)
    (hG.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi (g : Frame) : (∫ X, G g X ∂μ) = ∫ X, F X * f (X i) ∂μ := by
    have hp := closedPathProbability_preserving β hb N hs he g
    have hm := integral_map (μ := μ) hp.measurable.aemeasurable
      (hc.mul (f.continuous.comp (continuous_apply i))).aestronglyMeasurable
    rw [hp.map_eq] at hm
    change (∫ X, F X * f (X i) ∂μ) = (∫ X, F (rotatePath N g X) * f (act g (X i)) ∂μ) at hm
    simp only [hr] at hm
    exact hm.symm
  have hj (X : Polygon N) : (∫ g, G g X ∂rotations Space) =
      F X * ∫ x, f x ∂uniform := by
    rw [uniform_integral f f.continuous,
      ← integral_mul_right_eq_self (μ := rotations Space)
        (fun g => f (act g north)) (frame (X i))]
    simp only [G,act_mul,show act (frame (X i)) north = X i from swapFrame_left _ _,
      integral_const_mul]
  simp_rw [hi,hj] at hswap
  rw [integral_const,probReal_univ,one_smul,integral_mul_const] at hswap
  exact hswap

private theorem mask_telescopes {N : ℕ} (a : Fin N → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (s : Finset (Fin N)) : ‖1 - ∏ i ∈ s, a i‖ ≤ ∑ i ∈ s, ‖1 - a i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,show 1 - a i * ∏ j ∈ s, a j =
      (1-a i) + a i*(1-∏ j ∈ s, a j) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih

theorem weighted_mask_error {N : ℕ} {β B : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) {F : Polygon N → ℝ} (hc : Continuous F)
    (hr : ∀ g X, F (rotatePath N g X) = F X)
    (hB : (∫ X, F X ∂closedPathProbability β hb N hs he) ≤ B)
    (φ : Polygon N → ℂ) (hφ : ∀ᵐ X ∂closedPathProbability β hb N hs he, ‖φ X‖ ≤ F X)
    (f : Fin N → C(Point,ℂ)) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    ‖∫ X, φ X * (1-∏ i, f i (X i)) ∂closedPathProbability β hb N hs he‖ ≤
      B * ∑ i, ∫ x, ‖1-f i x‖ ∂uniform := by
  let μ := closedPathProbability β hb N hs he
  let H (i : Fin N) : C(Point,ℝ) := ⟨fun x => ‖1-f i x‖,by fun_prop⟩
  have hi (i : Fin N) : Integrable (fun X => F X * H i (X i)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  refine (norm_integral_le_of_norm_le (integrable_finsetSum Finset.univ (fun i _ => hi i)) ?_).trans ?_
  · filter_upwards [hφ] with X hX
    rw [norm_mul,← Finset.mul_sum]
    exact mul_le_mul hX (mask_telescopes (fun i => f i (X i)) (fun i => hf i _) _)
      (norm_nonneg _) ((norm_nonneg _).trans hX)
  · rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [weighted_marginal hb hs he hc hr i (H i)]
    exact mul_le_mul_of_nonneg_right hB (integral_nonneg (fun x => norm_nonneg (1-f i x)))

theorem unit_mask_error {N : ℕ} {β : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N)
    (φ : Polygon N → ℂ) (hφ : ∀ X, ‖φ X‖ ≤ 1)
    (f : Fin N → C(Point,ℂ)) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    ‖∫ X, φ X * (1-∏ i, f i (X i)) ∂closedPathProbability β hb N hs he‖ ≤
      ∑ i, ∫ x, ‖1-f i x‖ ∂uniform := by
  simpa only [one_mul] using weighted_mask_error hb hs he
    (F := fun _ => 1) continuous_const (fun _ _ => rfl) (B := 1) (by simp)
    φ (.of_forall hφ) f hf

private theorem major_rotate {N : ℕ} (hp : 0 < N) (β : ℝ) (m : ℕ) (g : Frame) (X : Polygon N) :
    major β m (rotatePath N g X) = major β m X := by
  have hm : polygonMean β (rotatePath N g X) = g.val (polygonMean β X) := by
    simp only [polygonMean,rotatePath,ContinuousMap.coe_mk,act_val,map_smul,map_sum]
  have hu (k : ℕ) : (markEdge β (rotatePath N g X) k).start = g.val (markEdge β X k).start := by
    simp only [markEdge,cyclePolygon_rotate hp,act_val,map_smul]
  simp only [major,meanSq,distSq,hm,hu,← map_sub,Unitary.norm_map]

theorem contact_mask_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (he : Even N) (hs : 6 ≤ N) (β : ℝ) (hb : 0 < β ∧ β < Real.pi),
        β ≤ Real.pi/4 → ∀ (e : Point) (h : ℝ) (f : Fin N → C(Point,ℂ)),
        (∀ i x, ‖f i x‖ ≤ 1) →
        (∀ m, 0 < m → m < N → ‖∫ X, ((pairWeight m β X:ℂ)*vertexObservable N m β h e X) *
          (1-∏ i, f i (X i)) ∂closedPathProbability β hb N hs he‖ ≤
          C*N*∑ i, ∫ x, ‖1-f i x‖ ∂uniform) ∧
        ‖∫ X, diagonalIntegrand β h e X * (1-∏ i, f i (X i))
          ∂closedPathProbability β hb N hs he‖ ≤ C*N*∑ i, ∫ x, ‖1-f i x‖ ∂uniform := by
  refine ⟨growth,growth_pos,?_⟩
  filter_upwards [eventually_ge_atTop 64] with N hn
  intro he hs β hb hu e h f hf
  have hp : 0 < N := by omega
  constructor
  · intro m _ hm
    exact weighted_mask_error hb hs he (major_cont _ _) (major_rotate hp β m)
      (major_bound hb hu hs he hn hm) _ (pair_major hb hs he hm h e) f hf
  · exact weighted_mask_error hb hs he (major_cont _ _) (major_rotate hp β 0)
      (major_bound hb hu hs he hn hp) _ (diagonal_major hb hs he h e) f hf


theorem diagonalContact_axis {N : ℕ} {β : ℝ} (h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    diagonalContact N β h e hb hs he = diagonalContact N β h north hb hs he := by
  let g := frame e
  have hn : 0 < N := by omega
  have heq (X : Polygon N) :
      diagonalIntegrand β h north (rotatePath N g X) = diagonalIntegrand β h e X := by
    let u := markEdge β X 0
    let v := markEdge β (rotatePath N g X) 0
    have hm : polygonMean β (rotatePath N g X) = g.val (polygonMean β X) := by
      simp only [polygonMean,rotatePath,ContinuousMap.coe_mk,act_val,map_smul,map_sum]
    have hj : v.jump = g.val u.jump := by
      simp only [v,u,MarkEdge.jump,markEdge,cyclePolygon_rotate hn,act_val,map_sub,map_smul]
    have hc : v.centered (polygonMean β (rotatePath N g X)) =
        g.val (u.centered (polygonMean β X)) := by
      simp only [v,u,MarkEdge.centered,MarkEdge.mid,markEdge,cyclePolygon_rotate hn,act_val,
        hm,map_sub,map_add,map_smul]
    have ha (z : Space) : ⟪north.val,g.val z⟫ = ⟪e.val,z⟫ := by
      have hf : g.val e.val = north.val := congrArg Subtype.val (swapFrame_right north e)
      rw [← hf,Unitary.inner_map_map]
    simp only [diagonalIntegrand,MarkEdge.curl_dot]
    unfold u v at hj hc
    simp only [hj,hc,ha,Unitary.inner_map_map]
  have hp := closedPathProbability_preserving β hb N hs he g
  have hi := integral_map (μ := closedPathProbability β hb N hs he) hp.measurable.aemeasurable
    (diagonalIntegrand_continuous N β h north).aestronglyMeasurable
  rw [hp.map_eq] at hi
  simp only [heq] at hi
  rw [diagonalContact,diagonalContact,hi]

theorem contactWindow_axis {N : ℕ} {β : ℝ} (h : ℝ) (e : Point)
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N) :
    contactWindow N 1 h e β = contactWindow N 1 h north β := by
  have heq (m : ℕ) : (vorticityValues N m β h e hb hs he).2 =
      (vorticityValues N m β h north hb hs he).2 := by
    simp only [vorticityValues,closedPathProbability_integral]
    exact congrArg (fun z => (N:ℂ) * (z / _)) (paired_vertex_axis m β h e hb hs)
  rw [contactWindow_eq _ _ _ hb hs he,contactWindow_eq _ _ _ hb hs he,
    diagonalContact_axis h e hb hs he]
  simp only [heq]

end Pendulum.Spherical
