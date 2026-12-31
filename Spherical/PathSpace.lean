module

public import Spherical.Axis
public import Spherical.WalkBound

/-!
# The space of N marked directions

The open walk takes N steps. A joint observable sees the first N
directions, with its last angular draw reserved for the return kernel.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

abbrev Polygon (N : ℕ) := Fin N → Point

def prefixPath (N : ℕ) (X : ℕ → Point) : Polygon N := fun i => X i.val

@[fun_prop] theorem prefixPath_continuous (N : ℕ) : Continuous (prefixPath N) :=
  continuous_pi fun _ => continuous_apply _

def rotatePath (N : ℕ) (g : Frame) : C(Polygon N, Polygon N) :=
  ⟨fun x i => act g (x i), continuous_pi fun i => (act_right g).comp (continuous_apply i)⟩

end Pendulum.Spherical
