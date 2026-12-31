module

public import Spherical.PathMeasureRiesz
public import Spherical.Joint
public import Spherical.WalkMass

/-!
# The positive measure of closed spherical walks

The finite Borel measure on the N ordered vertices represents the
regularized return limit for every continuous joint observable.
It is invariant under simultaneous orthogonal transformations.
Its mass is the free trace. No division by the mass is needed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology TangentFrame

theorem rotation_marginal {N : ℕ} (μ : Measure (Polygon N)) [IsFiniteMeasure μ]
    (h : ∀ g, MeasurePreserving (rotatePath N g) μ μ) (i : Fin N) :
    μ.map (fun X => X i) = μ Set.univ • uniform := by
  have : IsFiniteMeasure (μ Set.univ • uniform) := by
    constructor
    rw [smul_apply, show uniform Set.univ = 1 from measure_univ, smul_eq_mul, mul_one]
    exact measure_lt_top _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : Frame → Polygon N → ℝ := fun g X => f (act g (X i))
  have hc : Continuous (Function.uncurry F) :=
    f.continuous.comp (act_continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have hswap := integral_integral_swap (μ := rotations Space) (ν := μ) (f := F)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi (g : Frame) : (∫ X, F g X ∂μ) = ∫ X, f (X i) ∂μ := by
    have hm := integral_map (μ := μ) (h g).measurable.aemeasurable
      (f.continuous.comp (continuous_apply i)).aestronglyMeasurable
    rw [(h g).map_eq] at hm
    exact hm.symm
  have hj (X : Polygon N) : (∫ g, F g X ∂rotations Space) = ∫ x, f x ∂uniform := by
    rw [uniform_integral f f.continuous,
      ← integral_mul_right_eq_self (μ := rotations Space)
        (fun g => f (act g north)) (frame (X i))]
    simp only [act_mul, show act (frame (X i)) north = X i from swapFrame_left _ _]
    rfl
  simp_rw [hi,hj] at hswap
  rw [integral_const, probReal_univ, one_smul, integral_const] at hswap
  rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure]
  exact hswap

variable (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)

/-- The geometric closed-walk measure, with total mass given by the return trace. -/
def closedPathMeasure : Measure (Polygon N) :=
  PathRiesz.measure (jointIntegral β hb N hn) (jointIntegral_pos β hb N hn)

instance : IsFiniteMeasure (closedPathMeasure β hb N hn) := by
  unfold closedPathMeasure
  infer_instance

instance : (closedPathMeasure β hb N hn).Regular := by
  unfold closedPathMeasure
  infer_instance

theorem closedPathMeasure_integral (F : C(Polygon N,ℂ)) :
    (∫ X, F X ∂closedPathMeasure β hb N hn) = jointIntegral β hb N hn F :=
  PathRiesz.integral _ _ F

theorem closedPathMeasure_limit (F : C(Polygon N,ℂ)) :
    Tendsto (fun s => regularPath β N s F) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ X, F X ∂closedPathMeasure β hb N hn)) := by
  rw [closedPathMeasure_integral]
  exact jointIntegral_limit β hb N hn F

/-- Extension of the heat-kernel definition of closure to any joint
continuous function of the N vertices, with arbitrary dependence. -/
theorem closedPathMeasure_path_limit (F : C(Polygon N,ℂ)) :
    Tendsto (fun s => pathExpectation β N (fun X =>
      F (prefixPath N X) * returnKernel s (X 0, X N))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ X, F X ∂closedPathMeasure β hb N hn)) :=
  closedPathMeasure_limit β hb N hn F

theorem closedPathMeasure_preserving (g : Frame) :
    MeasurePreserving (rotatePath N g) (closedPathMeasure β hb N hn)
      (closedPathMeasure β hb N hn) :=
  PathRiesz.preserving _ _ _ (fun f => jointIntegral_rotate β hb N hn f g)

theorem closedPathMeasure_marginal (i : Fin N) :
    (closedPathMeasure β hb N hn).map (fun X => X i) =
      (closedPathMeasure β hb N hn) Set.univ • uniform :=
  rotation_marginal _ (closedPathMeasure_preserving β hb N hn) i

theorem closedPathMeasure_mass :
    ((closedPathMeasure β hb N hn).real Set.univ : ℂ) =
      closedWalk β (List.replicate N (Weight.ofC 1)) := by
  rw [← jointIntegral_one β hb N hn, ← closedPathMeasure_integral]
  simp only [one_apply, integral_const, Complex.real_smul, mul_one]

theorem closedPathMeasure_trace :
    ((closedPathMeasure β hb N hn).real Set.univ : ℂ) = diagonalTrace (fullStep β ^ N) := by
  rw [closedPathMeasure_mass, closedWalk_free_trace β hb N hn]

theorem closedPathMeasure_mass_series :
    (closedPathMeasure β hb N hn).real Set.univ =
      ∑' l : ℕ, (2 * (l:ℝ) + 1) * p l β ^ N := by
  apply Complex.ofReal_injective
  rw [closedPathMeasure_mass, closedWalk_free β hb N hn]

theorem closedPathMeasure_product (f : Fin N → C(Point,ℂ)) :
    (∫ X, ∏ i, f i (X i) ∂closedPathMeasure β hb N hn) =
      closedWalk β (List.ofFn fun i => Weight.ofC (f i)) := by
  rw [← jointIntegral_product β hb N hn, ← closedPathMeasure_integral]
  rfl

end Pendulum.Spherical
