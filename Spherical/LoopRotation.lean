module

public import Spherical.LoopProcess
public import Spherical.Axis

/-!
# Rotation invariance of the spherical Brownian loop

A simultaneous orthogonal transformation preserves every transition
density and the uniform starting law. Apply the change of variables at
each observation time, including the common endpoint of the loop.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped RealInnerProductSpace

namespace Loop

def rotateTest (g : Frame) (F : Test) : Test :=
  ⟨fun w => F (act g ∘ w),
    F.continuous.comp (continuous_pi fun t => (act_right g).comp (continuous_apply t))⟩

theorem tail_rotate {T s : ℝ} {L : List ℝ} (h : Valid T s L)
    (g : Frame) (F : Test) (x z : Point) (w : Sample) :
    tail T (rotateTest g F) L s x z w = tail T F L s (act g x) (act g z) (act g ∘ w) := by
  induction L generalizing s x w with
  | nil =>
    have hp : 0 < (T-s)/4 := by linarith [h.lt]
    simp only [tail, K, returnKernel_act _ hp, rotateTest, ContinuousMap.coe_mk]
  | cons t L ih =>
    rw [Valid] at h
    let f := fun y => K (t-s) (act g x,y) *
      tail T F L t y (act g z) (Function.update (act g ∘ w) t y)
    have hf : Continuous f :=
      ((K _).continuous.comp (continuous_const.prodMk continuous_id)).mul
        (tail_cont _ _ _ _ continuous_id continuous_const (continuous_const.update t continuous_id))
    rw [tail,tail, ← uniform_act g f hf]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hp : 0 < (t-s)/4 := by linarith [h.1]
    simp only [f,K,returnKernel_act _ hp,ih h.2, Function.comp_update]

theorem joint_rotate {T : ℝ} {L : List ℝ} (h : Valid T 0 L) (g : Frame) (F : Test) :
    joint T L (rotateTest g F) = joint T L F := by
  have hc : Continuous fun x => tail T F L 0 x x (fun _ => x) :=
    tail_cont _ _ _ _ continuous_id continuous_id (continuous_pi fun _ => continuous_id)
  unfold joint
  rw [← uniform_act g _ hc]
  exact integral_congr_ae (.of_forall fun x => tail_rotate h g F x x _)

end Loop

/-- Orthogonal transformations preserve the Brownian loop law on any
probability space carrying a process with the required distributions. -/
theorem IsBrownianLoop.rotate {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {T : ℝ} {Y : ℝ → A → Point} (h : IsBrownianLoop μ T Y) (g : Frame) :
    IsBrownianLoop μ T (fun s w => act g (Y s w)) := by
  refine ⟨h.positive,h.probability,fun s => (act_right g).measurable.comp (h.measurable s),
    fun w => (act_right g).comp (h.continuous w),(act_preserving g).comp h.initial,
    fun w => congrArg (act g) (h.closed w),?_⟩
  intro U hU F hF
  have hf : Loop.Uses (Loop.rotateTest g F) U := fun w v hw =>
    hF (act g ∘ w) (act g ∘ v) (fun u hu => congrArg (act g) (hw u hu))
  exact (h.distributions U hU _ hf).trans (Loop.joint_rotate (Loop.grid_valid h.positive U) g F)

/-- Projection onto e is the height after sending e to the north pole. -/
theorem height_rotate (e x : Point) : height (act (swapFrame e north) x) = ⟪e.val,x.val⟫ := by
  have he : (swapFrame e north).val e.val = north.val := congrArg Subtype.val (swapFrame_left e north)
  rw [← Unitary.inner_map_map (swapFrame e north) e.val x.val, he]
  exact (axis_inner 0 _).symm

end Pendulum.Spherical
