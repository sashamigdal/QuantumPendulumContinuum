module

public import Spherical.PathFunctional
public import Spherical.JointExtension

/-!
# Joint continuous observables of closed spherical walks

The mass at positive return time is the value on the constant one.
Its finite limit bounds the regularized functionals near zero, so the
product trace theorem extends to the entire continuous function space
on the N ordered vertices. The limiting functional preserves positivity,
real values and invariance under simultaneous rotations.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

theorem regularPath_product (β : ℝ) (N : ℕ) (s : ℝ) (f : Fin N → C(Point,ℂ)) :
    regularPath β N s (jointProduct f) =
      walkIntegral β (List.ofFn fun i => Weight.ofC (f i)) (returnKernel s) := by
  rw [regularPath_apply, walkIntegral_path, List.length_ofFn]
  simp_rw [jointProduct_prefix]

theorem regularPath_product_limit (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ)
    (hn : 6 ≤ N) (f : Fin N → C(Point,ℂ)) :
    Tendsto (fun s => regularPath β N s (jointProduct f)) (𝓝[>] (0 : ℝ))
      (𝓝 (closedWalk β (List.ofFn fun i => Weight.ofC (f i)))) := by
  simp_rw [regularPath_product]
  rw [closedWalk_trace β hb _ (by simpa)]
  exact closedWalk_limit β hb _ (by simpa)

theorem regularPath_mass (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    Tendsto (fun s => regularPath β N s 1) (𝓝[>] (0 : ℝ))
      (𝓝 (closedWalk β (List.replicate N (Weight.ofC 1)))) := by
  simpa only [jointProduct_one, List.ofFn_const] using
    regularPath_product_limit β hb N hn (fun _ => 1)

theorem regularPath_limit (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (F : C(Polygon N,ℂ)) : Tendsto (fun s => regularPath β N s F) (𝓝[>] (0 : ℝ))
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun s => regularPath β N s F))) := by
  let m := closedWalk β (List.replicate N (Weight.ofC 1))
  apply tendsto_nhds_limUnder
  refine joint_extension (regularPath β N) (fun f => ⟨_, regularPath_product_limit β hb N hn f⟩)
    (‖m‖+1) (by positivity) ?_ F
  filter_upwards [eventually_mem_nhdsWithin,
    (regularPath_mass β hb N hn).norm.eventually_lt_const (show ‖m‖ < ‖m‖+1 by linarith)]
      with s hs hmass
  intro G
  exact (regularPath_bound β N s hs G).trans
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hmass.le) (norm_nonneg _))

def jointLinear (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    C(Polygon N,ℂ) →ₗ[ℂ] ℂ where
  toFun F := limUnder (𝓝[>] (0 : ℝ)) fun s => regularPath β N s F
  map_add' F G := by
    simp_rw [map_add]
    exact ((regularPath_limit β hb N hn F).add (regularPath_limit β hb N hn G)).limUnder_eq
  map_smul' c F := by
    simp_rw [map_smul, RingHom.id_apply]
    exact ((regularPath_limit β hb N hn F).const_smul c).limUnder_eq

/-- The limiting return functional on all continuous joint observables. -/
def jointIntegral (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    C(Polygon N,ℂ) →L[ℂ] ℂ :=
  (jointLinear β hb N hn).mkContinuous (closedWalk β (List.replicate N (Weight.ofC 1))).re <| by
    intro F
    rw [mul_comm]
    exact le_of_tendsto_of_tendsto (regularPath_limit β hb N hn F).norm
      ((regularPath_mass β hb N hn).re.const_mul ‖F‖)
      (eventually_mem_nhdsWithin.mono fun s hs => regularPath_bound β N s hs F)

theorem jointIntegral_limit (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (F : C(Polygon N,ℂ)) : Tendsto (fun s => regularPath β N s F) (𝓝[>] (0 : ℝ))
      (𝓝 (jointIntegral β hb N hn F)) := regularPath_limit β hb N hn F

theorem jointIntegral_product (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (f : Fin N → C(Point,ℂ)) :
    jointIntegral β hb N hn (jointProduct f) = closedWalk β (List.ofFn fun i => Weight.ofC (f i)) :=
  tendsto_nhds_unique (jointIntegral_limit β hb N hn _) (regularPath_product_limit β hb N hn f)

theorem jointIntegral_one (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N) :
    jointIntegral β hb N hn 1 = closedWalk β (List.replicate N (Weight.ofC 1)) :=
  tendsto_nhds_unique (jointIntegral_limit β hb N hn _) (regularPath_mass β hb N hn)

theorem jointIntegral_pos (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (hF : ∀ x, 0 ≤ (F x).re) : 0 ≤ (jointIntegral β hb N hn F).re :=
  ge_of_tendsto (jointIntegral_limit β hb N hn F).re
    (eventually_mem_nhdsWithin.mono fun s hs => regularPath_pos β N s hs F hF)

theorem jointIntegral_real (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (hF : ∀ x, (F x).im = 0) : (jointIntegral β hb N hn F).im = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (jointIntegral_limit β hb N hn F).im tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun s hs => regularPath_real β N s hs F hF)

theorem jointIntegral_rotate (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (F : C(Polygon N,ℂ)) (g : Frame) :
    jointIntegral β hb N hn (F.comp (rotatePath N g)) = jointIntegral β hb N hn F :=
  tendsto_nhds_unique_of_eventuallyEq (jointIntegral_limit β hb N hn _)
    (jointIntegral_limit β hb N hn F)
    (eventually_mem_nhdsWithin.mono fun s hs => regularPath_rotate β N s hs F g)

end Pendulum.Spherical
