module

public import Spherical.LoopMesh

/-!
# The observation times and product tests of a timed heat word
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop

def sites : ℝ → List Step → List ℝ
  | _, [] => []
  | s, p::L => s :: sites (s+p.1) L

def finish : ℝ → List Step → ℝ
  | s, [] => s
  | s, p::L => finish (s+p.1) L

def obs : ℝ → List Step → Sample → ℂ
  | _, [], _ => 1
  | s, p::L, w => p.2 (w s) * obs (s+p.1) L w

end Pendulum.Spherical.Loop
