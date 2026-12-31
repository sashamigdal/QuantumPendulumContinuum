module

public import Spherical.LoopKernel

/-!
# Products of heat kernels with multiplication at their starting points
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory

abbrev Step := ℝ × C(Point,ℂ)

def kernelWord : List Step → Point → Point → ℂ
  | [], _, _ => 0
  | [p], x, z => p.2 x * K p.1 (x,z)
  | p::u::l, x, z => p.2 x * ∫ y, K p.1 (x,y) * kernelWord (u::l) y z ∂uniform

def opWord (L : List Step) : Op :=
  (L.map fun p => (Weight.ofC p.2).matrix * heatOp p.1).prod

theorem kernelWord_cont (L : List Step) : Continuous (Function.uncurry (kernelWord L)) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih =>
    cases L with
    | nil => unfold Function.uncurry; simp only [kernelWord]; fun_prop
    | cons u l =>
      unfold Function.uncurry
      simp only [kernelWord]
      refine (p.2.continuous.comp continuous_fst).mul (param ?_)
      exact ((K p.1).continuous.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
        (ih.comp (continuous_snd.prodMk continuous_fst.snd))

end Pendulum.Spherical.Loop
