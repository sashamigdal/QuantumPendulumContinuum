module

public import Spherical.LoopMesh

/-!
# Fourth powers of increments on the spherical path space
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop

def dist4 (s t : ℝ) : Test := ⟨fun w => ↑(dist (w s) (w t)^4 : ℝ), by fun_prop⟩

def interior (T : ℝ) (L : List ℝ) :=
  L.filter (fun t => decide (0 < t ∧ t < T))

end Pendulum.Spherical.Loop
