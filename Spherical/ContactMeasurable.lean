module

public import Spherical.VorticityUniform
public import Spherical.DiagonalContact

/-!
# Dependence of the vorticity integrals on the physical angle

At every positive return time the finite path formula is an iterated
integral of a jointly measurable function. Division by the regularized
return mass and passage to its pointwise limit give measurability of the
normalized expectations, including the coincident contribution.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory TangentFrame Filter Topology Set
open scoped RealInnerProductSpace Matrix

section
attribute [local instance] spaceMeas spaceBorel


theorem neighbor_joint_measurable {A : Type} [MeasurableSpace A]
    {x : A → Point} {β : A → ℝ} {u : A → Circle}
    (hx : Measurable x) (hb : Measurable β) (hu : Measurable u) :
    Measurable (fun a => neighbor (x a) (β a) (u a)) := by
  have he : MeasurableEmbedding (fun x : Point => x.val) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.measurableEmbedding
  apply he.measurable_comp_iff.mp
  have hv := (neighbor_measurable (Real.pi/2)).comp (hx.prodMk hu)
  have hw := he.measurable.comp hv
  simp only [Function.comp_def,neighbor_val,Real.cos_pi_div_two,Real.sin_pi_div_two,
    zero_smul,one_smul,zero_add] at hw ⊢
  exact ((Real.continuous_cos.measurable.comp hb).smul (he.measurable.comp hx)).add
    ((Real.continuous_sin.measurable.comp hb).smul hw)

end

theorem pathIntegral_joint_measurable (N : ℕ) {A : Type} [MeasurableSpace A]
    {x : A → Point} {β : A → ℝ} (hx : Measurable x) (hb : Measurable β)
    {F : A × (ℕ → Point) → ℂ} (hF : Measurable F) :
    Measurable (fun a => pathIntegral (β a) N (x a) (fun X => F (a,X))) := by
  induction N generalizing A with
  | zero =>
    have hm : Measurable (fun a => (fun _ : ℕ => x a)) := Measurable.of_eval fun _ => hx
    exact hF.comp (measurable_id.prodMk hm)
  | succ n ih =>
    have hm : Measurable (fun p : (A × Circle) × (ℕ → Point) => pathCons (x p.1.1) p.2) := by
      apply Measurable.of_eval
      intro k
      cases k with
      | zero => exact hx.comp measurable_fst.fst
      | succ j => exact measurable_snd.eval (a := j)
    have hg := hF.comp (measurable_fst.fst.prodMk hm)
    have hr := ih (neighbor_joint_measurable (hx.comp measurable_fst)
      (hb.comp measurable_fst) measurable_snd) (hb.comp measurable_fst) hg
    exact (hr.stronglyMeasurable.integral_prod_right' (ν := direction)).measurable


theorem regularPath_joint_measurable {N : ℕ} (s : ℝ) (F : Ioo (0:ℝ) Real.pi → C(Polygon N,ℂ))
    (hf : Measurable (fun p : Ioo (0:ℝ) Real.pi × Polygon N => F p.1 p.2)) :
    Measurable (fun β : Ioo (0:ℝ) Real.pi => regularPath β.val N s (F β)) := by
  have ht : Measurable (fun p : (Ioo (0:ℝ) Real.pi × Point) × (ℕ → Point) =>
      F p.1.1 (prefixPath N p.2) * returnKernel s (p.2 0,p.2 N)) :=
    (hf.comp (measurable_fst.fst.prodMk ((prefixPath_continuous N).measurable.comp
      measurable_snd))).mul ((returnKernel s).continuous.measurable.comp
        ((measurable_snd.eval (a := 0)).prodMk (measurable_snd.eval (a := N))))
  exact ((pathIntegral_joint_measurable N measurable_snd
    (measurable_subtypeVal.comp measurable_fst) ht).stronglyMeasurable.integral_prod_right'
      (ν := uniform)).measurable

theorem probability_integral_measurable {N : ℕ} (hs : 6 ≤ N) (he : Even N)
    (F : Ioo (0:ℝ) Real.pi → C(Polygon N,ℂ))
    (hf : Measurable (fun p : Ioo (0:ℝ) Real.pi × Polygon N => F p.1 p.2)) :
    Measurable (fun β : Ioo (0:ℝ) Real.pi =>
      ∫ X, F β X ∂closedPathProbability β β.property N hs he) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (fun s => (regularPath_joint_measurable s F hf).div
      (regularPath_joint_measurable (N := N) s (fun _ => 1) measurable_const)) ?_
  exact tendsto_pi_nhds.mpr fun β => closedPathProbability_limit β β.property N hs he (F β)

@[fun_prop] private theorem radius_continuous :
    Continuous (fun β : Ioo (0:ℝ) Real.pi => polygonRadius β.val) := by
  unfold polygonRadius
  apply Continuous.div continuous_const (by fun_prop)
  intro β
  have h := Real.sin_pos_of_pos_of_lt_pi (half_pos β.property.1)
    (show β.val/2 < Real.pi by linarith [β.property.2,Real.pi_pos])
  positivity

private theorem joint_pairWeight (N m : ℕ) :
    Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => pairWeight m p.1 p.2) := by
  have hd (v w : Space) : v.ofLp ⬝ᵥ w.ofLp = ⟪v,w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  have hr : Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => polygonRadius p.1.val) :=
    radius_continuous.comp continuous_fst
  simp only [pairWeight,MarkEdge.weight,MarkEdge.contact,MarkEdge.curl,hd,
    MarkEdge.centered,MarkEdge.mid,MarkEdge.jump,markEdge,polygonMean]
  fun_prop

theorem vorticityValues_measurable {N : ℕ} (hs : 6 ≤ N) (he : Even N)
    (m : ℕ) (h : ℝ) (e : Point) :
    Measurable (fun β : Ioo (0:ℝ) Real.pi => (vorticityValues N m β h e β.property hs he).2) := by
  let F : Ioo (0:ℝ) Real.pi → C(Polygon N,ℂ) := fun β =>
    ⟨fun X => (pairWeight m β X:ℂ) * vertexObservable N m β h e X,by fun_prop⟩
  have hv : Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => vertexObservable N m p.1 h e p.2) := by
    have hr : Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => polygonRadius p.1.val) :=
      radius_continuous.comp continuous_fst
    simp only [vertexObservable,ContinuousMap.coe_mk,axisVertexQ,axisVertexHeight]
    fun_prop
  exact measurable_const.mul (probability_integral_measurable hs he F
    (((joint_pairWeight N m).ofReal.mul hv).measurable))

theorem diagonalContact_measurable {N : ℕ} (hs : 6 ≤ N) (he : Even N) (h : ℝ) (e : Point) :
    Measurable (fun β : Ioo (0:ℝ) Real.pi => diagonalContact N β h e β.property hs he) := by
  let F : Ioo (0:ℝ) Real.pi → C(Polygon N,ℂ) := fun β =>
    ⟨diagonalIntegrand β h e, diagonalIntegrand_continuous N β h e⟩
  have hf : Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => diagonalIntegrand p.1 h e p.2) := by
    have hr : Continuous (fun p : Ioo (0:ℝ) Real.pi × Polygon N => polygonRadius p.1.val) :=
      radius_continuous.comp continuous_fst
    simp only [diagonalIntegrand,MarkEdge.curl_dot,MarkEdge.centered,MarkEdge.mid,MarkEdge.jump,
      markEdge,polygonMean]
    fun_prop
  exact measurable_const.mul (probability_integral_measurable hs he F hf.measurable)

end Pendulum.Spherical
