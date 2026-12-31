module

public import Spherical.FieldOdd
public import Spherical.MeanLimit

/-!
# Endpoint factors of the vertex response

Here X and Y act on the original, physical directions at the second
and initial vertices. The change to slow directions conjugates X by
the parity operator at odd separation. The common real source leaves
the difference of the arc fields fixed.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

def secondFieldMark (even : Bool) (X : Op) (d : ℝ) : Op :=
  (if even then X else parity * X * parity) * phase (secondPhaseArg even d)

def fieldMarkedTrace (even : Bool) (X Y : Op) (N m : ℕ) (δ a b z : ℝ) : ℂ :=
  let U := secondFieldMark even X (a-b)
  let V := Y * phase (a-b)
  diagonalTrace (pair δ (a+z) ^ (m/2) * (if even then U else oddJoin δ (a+z) (b+z) U) *
    pair δ (b+z) ^ ((N-m)/2) * V)

def fieldMarkedResponse (even : Bool) (X Y : Op) (a b t u : ℝ) : ℂ :=
  fieldTraceResponse a b t u (secondFieldMark even X (a-b)) (Y * phase (a-b))

variable {N m : ℕ → ℕ} {δ a b : ℕ → ℝ} {a₀ b₀ t u : ℝ}

theorem fieldMarkedTrace_deriv_limit (even : Bool) (X Y : Op)
    (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((pairs m n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((pairs (N-m) n:ℝ)*(δ n)^2)) atTop (𝓝 u)) :
    Tendsto (fun n => deriv (fieldMarkedTrace even X Y (N n) (m n) (δ n) (a n) (b n)) 0)
      atTop (𝓝 (fieldMarkedResponse even X Y a₀ b₀ t u)) := by
  have hy := Strong.of_norm
    ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb)).const_mul Y)
  have hx : Strong (fun n => secondFieldMark even X (a n-b n)) (secondFieldMark even X (a₀-b₀)) := by
    unfold secondFieldMark secondPhaseArg
    cases even
    · exact Strong.of_norm
        ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb)).const_mul _)
    · exact Strong.of_norm
        ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb).neg).const_mul _)
  cases even
  · exact odd_endpoint_field_deriv_limit ht hu hd hp ha hb hr hs hx hy
  · exact endpoint_field_deriv_limit ht hu hd hp ha hb hr hs hx hy

end Pendulum.Spherical
