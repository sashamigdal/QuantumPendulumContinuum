module

public import Spherical.LoopDist

/-!
# A positive functional on the compact product of the spheres

Refine the observation set over all finite subsets of time. Integrating
out unused sites makes every finite-dimensional marginal eventually
constant. A single ultrafilter chooses a limit on the entire space of
continuous tests. All finite marginals are independent of this choice.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology

variable {T s : ℝ} {L : List ℝ}

theorem tail_add (T : ℝ) (F G : Test) (L : List ℝ) (s : ℝ) (x z : Point) (w : Sample) :
    tail T (F+G) L s x z w = tail T F L s x z w + tail T G L s x z w := by
  induction L generalizing s x w with
  | nil => simp [tail,mul_add]
  | cons t L ih =>
    simp only [tail,ih,mul_add]
    exact integral_add (tail_int ..) (tail_int ..)

theorem tail_smul (T : ℝ) (c : ℂ) (F : Test) (L : List ℝ) (s : ℝ) (x z : Point) (w : Sample) :
    tail T (c • F) L s x z w = c * tail T F L s x z w := by
  induction L generalizing s x w with
  | nil => simp [tail,mul_left_comm]
  | cons t L ih => simp only [tail,ih,mul_left_comm _ c,integral_const_mul]

def functional (T : ℝ) (L : List ℝ) : Test →ₗ[ℂ] ℂ where
  toFun := joint T L
  map_add' F G := by
    simp only [joint,tail_add]
    exact integral_add (joint_int ..) (joint_int ..)
  map_smul' c F := by simp only [joint,tail_smul,integral_const_mul,RingHom.id_apply,smul_eq_mul]

theorem tail_pos {F : Test} (hf : ∀ w, 0 ≤ (F w).re) (h : Valid T s L)
    (x z : Point) (w : Sample) : 0 ≤ (tail T F L s x z w).re := by
  induction L generalizing s x w with
  | nil =>
    rw [tail,K_real (sub_pos.mpr h.lt),Complex.re_ofReal_mul]
    exact mul_nonneg (norm_nonneg _) (hf _)
  | cons t L ih =>
    rw [Valid] at h
    rw [tail,show Complex.re = RCLike.re (K := ℂ) from rfl,← integral_re (tail_int ..)]
    refine integral_nonneg fun y => ?_
    rw [K_real (sub_pos.mpr h.1), RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact mul_nonneg (norm_nonneg _) (ih h.2 _ _)

theorem joint_pos {F : Test} (hf : ∀ w, 0 ≤ (F w).re) (h : Valid T 0 L) :
    0 ≤ (joint T L F).re := by
  rw [joint,show Complex.re = RCLike.re (K := ℂ) from rfl,← integral_re (joint_int ..)]
  exact integral_nonneg fun _ => tail_pos hf h _ _ _

theorem tail_bound (F : Test) (h : Valid T s L) (x z : Point) (w : Sample) :
    ‖tail T F L s x z w‖ ≤ ‖K (T-s) (x,z)‖ * ‖F‖ := by
  induction L generalizing s x w with
  | nil => rw [tail,norm_mul]; gcongr; exact F.norm_coe_le_norm _
  | cons t L ih =>
    rw [Valid] at h
    rw [tail]
    let g := fun y => K (t-s) (x,y) * K (T-t) (y,z)
    have hi : Integrable g uniform := cint (by unfold g; fun_prop)
    have he : (∫ y, g y ∂uniform) = K (T-s) (x,z) := by
      unfold g
      rw [K_comp (sub_pos.mpr h.1) (sub_pos.mpr h.2.lt), show t-s+(T-t)=T-s by ring]
    refine (norm_integral_le_of_norm_le (hi.re.mul_const ‖F‖) (.of_forall fun y => ?_)).trans ?_
    · rw [norm_mul]
      have eg : (g y).re = ‖K (t-s) (x,y)‖ * ‖K (T-t) (y,z)‖ := by
        unfold g
        conv => lhs; rw [K_real (sub_pos.mpr h.1),K_real (sub_pos.mpr h.2.lt)]
        simp
      rw [RCLike.re_to_complex,eg,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih h.2 y _) (norm_nonneg _)
    · rw [integral_mul_const, integral_re hi, he]
      exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _)

theorem joint_bound (F : Test) (h : Valid T 0 L) : ‖joint T L F‖ ≤ mass T * ‖F‖ := by
  unfold joint
  refine (norm_integral_le_of_norm_le_const (C := mass T * ‖F‖) (.of_forall ?_)).trans ?_
  · intro x
    simpa only [sub_zero,K_diag h.lt,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mass_pos h.lt)] using tail_bound F h x x (fun _ => x)
  · simp

def grid (T : ℝ) (S : Finset ℝ) := interior T (S.sort (· ≤ ·))

theorem grid_valid (hT : 0 < T) (S : Finset ℝ) : Valid T 0 (grid T S) := by
  apply valid_of_sorted _ hT
  · intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  · exact ((Finset.sortedLT_sort S).pairwise.sublist List.filter_sublist).sortedLT

theorem joint_grid {F : Test} {U S : Finset ℝ} (hT : 0 < T)
    (h : Uses F U) (hUS : U ⊆ S) : joint T (grid T S) F = joint T (grid T U) F := by
  have e : (grid T S).filter (· ∈ U) = grid T U := by
    apply List.SortedLT.eq_of_mem_iff
      ((grid_valid hT S).sorted.pairwise.sublist List.filter_sublist).sortedLT (grid_valid hT U).sorted
    intro t
    simp only [grid,interior,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hUS h.1,h.2⟩,h.1⟩⟩
  unfold joint
  exact integral_congr_ae (.of_forall fun x => (tail_filter h (grid_valid hT S) x x _).trans
    (by rw [e]))

def fine := Ultrafilter.of (atTop : Filter (Finset ℝ))

def val (T : ℝ) (F : Test) :=
  limUnder (fine : Filter (Finset ℝ)) fun S => joint T (grid T S) F

theorem val_limit (hT : 0 < T) (F : Test) :
    Tendsto (fun S => joint T (grid T S) F) (fine : Filter (Finset ℝ)) (𝓝 (val T F)) := by
  let f := fun S => joint T (grid T S) F
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) (mass T * ‖F‖)).ultrafilter_le_nhds
    (fine.map f) (le_principal_iff.mpr (show ∀ᶠ S in (fine : Filter (Finset ℝ)),
      f S ∈ Metric.closedBall (0:ℂ) (mass T * ‖F‖) from .of_forall fun S => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact joint_bound F (grid_valid hT S)))
  have h : Tendsto f (fine : Filter (Finset ℝ)) (𝓝 z) := hz
  unfold val
  rw [h.limUnder_eq]
  exact h

def limit (hT : 0 < T) : Test →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := val T
       map_add' := fun F G => by
         apply tendsto_nhds_unique (val_limit hT _)
         refine ((val_limit hT F).add (val_limit hT G)).congr fun S => ?_
         exact (map_add (functional T (grid T S)) F G).symm
       map_smul' := fun c F => by
         apply tendsto_nhds_unique (val_limit hT _)
         refine ((val_limit hT F).const_smul c).congr fun S => ?_
         exact (map_smul (functional T (grid T S)) c F).symm } : Test →ₗ[ℂ] ℂ)
    (mass T) fun F => le_of_tendsto (val_limit hT F).norm
      (.of_forall fun S => joint_bound F (grid_valid hT S))

theorem limit_pos (hT : 0 < T) (F : Test) (hf : ∀ w, 0 ≤ (F w).re) : 0 ≤ (limit hT F).re :=
  ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (val_limit hT F))
    (.of_forall fun S => joint_pos hf (grid_valid hT S))

theorem limit_grid (hT : 0 < T) {F : Test} {U : Finset ℝ} (hf : Uses F U) :
    limit hT F = joint T (grid T U) F := by
  apply tendsto_nhds_unique (val_limit hT F)
  refine tendsto_const_nhds.congr' ?_
  exact ((eventually_ge_atTop U).filter_mono (Ultrafilter.of_le _)).mono
    fun _ h => (joint_grid hT hf h).symm

end Pendulum.Spherical.Loop
