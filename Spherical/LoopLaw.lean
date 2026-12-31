module

public import Spherical.LoopFunctional

/-!
# The free spherical bridge with a uniform starting point

The compact product carries its Borel measure. Finite observations have
the heat-kernel densities, including the factor for return to the origin
of the loop. Division by the diagonal kernel normalizes this measure.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology

/-- A separate type keeps the Borel space of the uncountable compact
product distinct from the cylindrically generated measurable space. -/
def Ω := Sample

instance : TopologicalSpace Ω := inferInstanceAs (TopologicalSpace Sample)
instance : T2Space Ω := inferInstanceAs (T2Space Sample)
instance : CompactSpace Ω := inferInstanceAs (CompactSpace Sample)
instance : MeasurableSpace Ω := borel _
instance : BorelSpace Ω := ⟨rfl⟩

def path (w : Ω) : Sample := w

theorem path_cont : Continuous path := continuous_id (X := Sample)

def readTest (F : Test) : C(Ω,ℂ) := ⟨fun w => F (path w),F.continuous.comp path_cont⟩

variable {T : ℝ}

def liftLimit (hT : 0 < T) : C(Ω,ℂ) →L[ℂ] ℂ :=
  (limit hT).comp (ContinuousMap.compCLM ℂ ℂ (⟨fun w : Sample => (w : Ω),continuous_id⟩ : C(Sample,Ω)))

theorem lift_pos (hT : 0 < T) (F : C(Ω,ℂ)) (hF : ∀ w, 0 ≤ (F w).re) :
    0 ≤ (liftLimit hT F).re :=
  limit_pos hT ((ContinuousMap.compCLM ℂ ℂ
    (⟨fun w : Sample => (w : Ω),continuous_id⟩ : C(Sample,Ω))) F) hF

def raw (hT : 0 < T) := PathRiesz.measure (liftLimit hT) (lift_pos hT)

instance (hT : 0 < T) : IsFiniteMeasure (raw hT) := by unfold raw; infer_instance

theorem raw_grid (hT : 0 < T) {F : Test} {U : Finset ℝ} (hf : Uses F U) :
    (∫ w, F (path w) ∂raw hT) = joint T (grid T U) F :=
  (PathRiesz.integral (liftLimit hT) (lift_pos hT) (readTest F)).trans (limit_grid hT hf)

theorem raw_mass (hT : 0 < T) : (raw hT).real Set.univ = mass T := by
  have he := raw_grid hT (F := 1) (U := ∅) (fun _ _ _ => rfl)
  simpa [grid,interior,joint,tail,K_diag hT,Complex.real_smul] using he

theorem raw_pos (hT : 0 < T) : 0 < raw hT Set.univ :=
  (ENNReal.toReal_pos_iff.mp (show 0 < (raw hT).real Set.univ by
    rw [raw_mass]; exact mass_pos hT)).1

def law (hT : 0 < T) := (raw hT Set.univ)⁻¹ • raw hT

instance probability (hT : 0 < T) : IsProbabilityMeasure (law hT) := by
  constructor
  rw [law,smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (raw_pos hT).ne' (measure_lt_top _ _).ne

def Z (s : ℝ) (w : Ω) := path w s

theorem Z_meas (s : ℝ) : Measurable (Z s) :=
  ((continuous_apply s).comp path_cont).measurable

theorem law_grid (hT : 0 < T) {F : Test} {U : Finset ℝ} (hf : Uses F U) :
    (mass T : ℂ) * (∫ w, F (path w) ∂law hT) = joint T (grid T U) F := by
  rw [law,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    ← Measure.real_def,raw_mass,Complex.ofReal_inv,raw_grid hT hf,
    mul_inv_cancel_left₀ (by exact_mod_cast (mass_pos hT).ne')]

theorem grid_eq {U : Finset ℝ} {L : List ℝ} (hT : 0 < T)
    (hs : L.SortedLT) (h : ∀ t, t ∈ L ↔ t ∈ U ∧ 0 < t ∧ t < T) :
    grid T U = L := by
  apply (grid_valid hT U).sorted.eq_of_mem_iff hs
  intro t
  simp [grid,interior,h]

theorem marginal (hT : 0 < T) : MeasurePreserving (Z 0) (law hT) uniform := by
  refine ⟨Z_meas _,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  let F : Test := ⟨fun w => ↑(f (w 0)),by fun_prop⟩
  have hf : Uses F {0} := fun w v h => by
    change (f (w 0) : ℂ) = f (v 0)
    rw [h _ (by simp)]
  have he := law_grid hT hf
  have e : grid T {0} = [] := grid_eq hT List.sortedLT_nil (by simp)
  rw [e] at he
  change (mass T : ℂ) * (∫ w, (f (Z 0 w) : ℂ) ∂law hT) =
    ∫ x, K (T-0) (x,x) * (f x : ℂ) ∂uniform at he
  simp_rw [sub_zero,K_diag hT,integral_const_mul,integral_complex_ofReal] at he
  rw [integral_map (Z_meas _).aemeasurable f.continuous.aestronglyMeasurable]
  exact Complex.ofReal_injective (mul_left_cancel₀ (by exact_mod_cast (mass_pos hT).ne') he)

set_option maxHeartbeats 500000 in
theorem closed (hT : 0 < T) : Z 0 =ᵐ[law hT] Z T := by
  have hf : Uses (dist4 0 T) {0,T} := by
    intro w v h
    simp [dist4,h 0 (by simp),h T (by simp)]
  have he := law_grid hT hf
  have e : grid T {0,T} = [] := grid_eq hT List.sortedLT_nil (by simp)
  have hh : (∫ w, dist (Z 0 w) (Z T w)^4 ∂law hT) = 0 := by
    rw [e] at he
    have hg : joint T [] (dist4 0 T) = 0 := by simp [joint,tail,dist4]
    rw [hg] at he
    have hz := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (mass_pos hT).ne')
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← integral_complex_ofReal]
    exact hz
  have hi : Integrable (fun w => dist (Z 0 w) (Z T w)^4) (law hT) :=
    (show Continuous (fun w => dist (Z 0 w) (Z T w)^4) from
      ((((continuous_apply 0).comp path_cont).dist ((continuous_apply T).comp path_cont)).pow 4)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => by positivity) hi).mp hh] with w hw
  simpa using hw

end Pendulum.Spherical.Loop
