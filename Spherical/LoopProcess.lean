module

public import Spherical.LoopLaw
public import Spherical.LoopMomentJoint
public import Spherical.LoopContinuous
public import Spherical.LoopObs

/-!
# The spherical Brownian loop

The law is specified by the finite-dimensional distributions of the
bridge. A test may depend jointly on any finite set of times, including
both endpoints. The kernel is that of Δ/4. The process has continuous
sample paths and returns to its uniformly distributed starting point.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set

/-- The heat-kernel characterization of the free Brownian loop of length T.
The factor on the left is the diagonal heat kernel. On the right the
observation times strictly between the endpoints are taken in order. -/
structure IsBrownianLoop {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (T : ℝ) (Y : ℝ → A → Point) : Prop where
  positive : 0 < T
  probability : IsProbabilityMeasure μ
  measurable : ∀ s, Measurable (Y s)
  continuous : ∀ w, Continuous (fun s => Y s w)
  initial : MeasurePreserving (Y 0) μ uniform
  closed : ∀ w, Y 0 w = Y T w
  distributions : ∀ (U : Finset ℝ), (∀ u ∈ U, u ∈ Icc (0:ℝ) T) →
    ∀ (F : Loop.Test), Loop.Uses F U →
    (Loop.mass T : ℂ) * (∫ w, F (fun t => Y t w) ∂μ) =
      Loop.joint T (Loop.grid T U) F

namespace Loop

variable {T : ℝ}

theorem fourth_moment (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      (∫ w, dist (Z s w) (Z t w) ^ 4 ∂law hT) ≤ C * (s-t)^2 := by
  obtain ⟨C,hC,h⟩ := joint_moment hT
  have hm := mass_pos hT
  have key (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ T) (hst : s < t) :
      (∫ w, dist (Z s w) (Z t w) ^ 4 ∂law hT) ≤ C / mass T * (s-t)^2 := by
    have hf : Uses (dist4 s t) {s,t} := by
      intro w v hv
      simp [dist4,hv s (by simp),hv t (by simp)]
    have e : grid T {s,t} = interior T [s,t] := by
      have ho : [s,t].SortedLT := by
        rw [List.sortedLT_cons,List.sortedLT_cons]
        exact ⟨by simpa using hst, by simp, List.sortedLT_nil⟩
      exact grid_eq hT (ho.pairwise.sublist List.filter_sublist).sortedLT
        (by intro u; simp [interior])
    have he := law_grid hT hf
    rw [e] at he
    have hb := h s t hs hst.le ht
    rw [← he,Complex.re_ofReal_mul] at hb
    change mass T * (∫ w, ↑(dist (Z s w) (Z t w) ^ 4 : ℝ) ∂law hT : ℂ).re ≤ _ at hb
    rw [integral_complex_ofReal,Complex.ofReal_re] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hm,mul_comm]
    exact hb
  refine ⟨C / mass T,div_nonneg hC hm.le,?_⟩
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact key s t hs.1 ht.2 hst
  · simp
  · simpa only [dist_comm (Z t _) (Z s _),sub_sq_comm t s] using key t s ht.1 hs.2 hts

/-- Construct the continuous modification and change it on a null set
to make both endpoints equal on every path. -/
theorem exists_process (hT : 0 < T) :
    ∃ Y : ℝ → Ω → Point, IsBrownianLoop (law hT) T Y := by
  obtain ⟨C,hC,h4⟩ := fourth_moment hT
  obtain ⟨Y,hY,hc,he⟩ := loop_continuous (μ := law hT) Z hT hC (fun s _ => Z_meas s) h4
  have h0 := he 0 (left_mem_Icc.mpr hT.le)
  have h1 := he T (right_mem_Icc.mpr hT.le)
  let E := {w | Y 0 w = Y T w}
  have hE : MeasurableSet E := measurableSet_eq_fun (hY _) (hY _)
  have ha : ∀ᵐ w ∂law hT, w ∈ E := h0.trans ((closed hT).trans h1.symm)
  let X := fun s => E.piecewise (Y s) (fun _ => north)
  have hx (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : X s =ᵐ[law hT] Z s := by
    filter_upwards [ha,he s hs] with w hw hw'
    rw [show X s w = Y s w from piecewise_eq_of_mem _ _ _ hw,hw']
  refine ⟨X,hT,probability hT,fun s => Measurable.piecewise hE (hY s) measurable_const,
    ?_,?_,?_,?_⟩
  · intro w
    by_cases hw : w ∈ E
    · simpa only [X,piecewise_eq_of_mem _ _ _ hw] using hc w
    · simp only [X,piecewise_eq_of_notMem _ _ _ hw]
      exact continuous_const
  · refine ⟨Measurable.piecewise hE (hY 0) measurable_const,?_⟩
    rw [Measure.map_congr (hx 0 (left_mem_Icc.mpr hT.le))]
    exact (marginal hT).map_eq
  · intro w
    by_cases hw : w ∈ E
    · simp only [X,piecewise_eq_of_mem _ _ _ hw]; exact hw
    · simp only [X,piecewise_eq_of_notMem _ _ _ hw]
  · intro U hU F hF
    rw [← law_grid hT hF]
    congr 1
    refine integral_congr_ae ?_
    have hu : ∀ᵐ w ∂law hT, ∀ u ∈ U, X u w = Z u w :=
      (eventually_all_finset U).mpr (fun u h => hx _ (hU u h))
    filter_upwards [hu] with w hw
    exact hF _ _ hw

def process (hT : 0 < T) : ℝ → Ω → Point := (exists_process hT).choose

theorem process_spec (hT : 0 < T) : IsBrownianLoop (law hT) T (process hT) :=
  (exists_process hT).choose_spec

end Loop

/-- Every continuous cylinder observable has a genuine Bochner integral. -/
theorem IsBrownianLoop.test_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {T : ℝ} {Y : ℝ → A → Point} (h : IsBrownianLoop μ T Y)
    {U : Finset ℝ} {F : Loop.Test} (hf : Loop.Uses F U) :
    Integrable (fun w => F (fun t => Y t w)) μ := by
  let := h.probability
  let ext (v : U → Point) : Loop.Sample := fun t => if hu : t ∈ U then v ⟨t, hu⟩ else north
  have hc : Continuous ext := by
    refine continuous_pi fun t => ?_
    by_cases hu : t ∈ U
    · simpa [ext,hu] using (continuous_apply (⟨t, hu⟩ : U) (A := fun _ => Point))
    · simp [ext,hu]
      exact continuous_const
  have hm : Measurable (fun w (u : U) => Y u w) := Measurable.of_eval fun u => h.measurable u
  have eq : (fun w => F (fun t => Y t w)) = (F ∘ ext) ∘ (fun w (u : U) => Y u w) := by
    funext w
    exact hf _ _ fun u hu => by simp [ext,hu]
  refine Integrable.of_bound ?_ ‖F‖ (.of_forall fun w => F.norm_coe_le_norm _)
  rw [eq]
  exact ((F.continuous.comp hc).measurable.comp hm).aestronglyMeasurable

open Loop in
/-- The joint distributions give the trace identity for every subdivision
of the loop and every continuous factor at each observation time. -/
theorem IsBrownianLoop.trace {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {T : ℝ} {Y : ℝ → A → Point} (h : IsBrownianLoop μ T Y)
    (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1) (he : finish 0 L = T) :
    (mass T : ℂ) * (∫ w, obs 0 L (fun s => Y s w) ∂μ) = diagonalTrace (opWord L) := by
  subst T
  have hv := sites_valid L hne hp
  have hm (u : ℝ) : u ∈ (sites 0 L).toFinset ↔ u = 0 ∨ u ∈ (sites 0 L).tail := by
    rw [List.mem_toFinset]
    conv => lhs; rw [sites_eq L hne,List.mem_cons]
  have hu : ∀ u ∈ (sites 0 L).toFinset, u ∈ Icc (0:ℝ) (finish 0 L) := by
    intro u hmem
    rcases (hm u).mp hmem with rfl | hmem
    · exact left_mem_Icc.mpr h.positive.le
    · exact Ioo_subset_Icc_self (hv.bounds hmem)
  have hg : grid (finish 0 L) (sites 0 L).toFinset = (sites 0 L).tail := by
    apply grid_eq h.positive hv.sorted
    intro u
    rw [hm]
    exact ⟨fun hmem => ⟨Or.inr hmem,hv.bounds hmem⟩,
      fun q => q.1.resolve_left q.2.1.ne'⟩
  have e := h.distributions _ hu _ (observe_uses L)
  rw [hg,joint_trace L hne hp] at e
  exact e

end Pendulum.Spherical
