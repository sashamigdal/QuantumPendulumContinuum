module

public import Spherical.FieldJoin
public import Spherical.MeanSource

/-!
# A common polar field and the mean of the vertices

Both arcs acquire the same scalar field increment, so the endpoint
phases remain constant in the limit. The two terms in the derivative
insert the field derivative of the potential on the corresponding arc.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

private def counts (t : ℝ) (n : ℕ) := ⌊t / (2 * mesh n ^ 2)⌋₊

private theorem counts_clock {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => 2 * ((counts t n:ℝ) * mesh n ^ 2)) atTop (𝓝 t) :=
  (floor_clock mesh_limit mesh_pos ht).congr' (.of_forall fun n => by dsimp [counts]; ring)

/-- The strong derivative of the rotor with respect to the polar field. -/
theorem rotor_field_deriv (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Modes) :
    HasDerivAt (fun z : ℝ => rotor (b+z) t v) (rotorResponse b t v) 0 := by
  apply hasDerivAt_of_moving_slopes
    (f := fun n z => (pair (mesh n) (b+z) ^ counts t n) v)
  · intro z
    exact pair_strong ht mesh_limit mesh_pos tendsto_const_nhds (counts_clock ht) v
  · intro k hk c hc
    exact (arcSlope_strong (r := counts t ∘ k) ht (mesh_limit.comp hk)
      (hk.eventually mesh_pos) (tendsto_const_nhds (x := b))
      ((floor_clock mesh_limit mesh_pos ht).comp hk) hc).point v

/-- The limiting vertex trace with an extra common field. -/
def commonTrace (even : Bool) (a b t u z : ℝ) : ℂ :=
  form (phase (a-b) * rotor (a+z) t)
    (phase (secondPhaseArg even (a-b)) * rotor (b+z) u)

def commonResponse (even : Bool) (a b t u : ℝ) : ℂ :=
  fieldTraceResponse a b t u (phase (secondPhaseArg even (a-b))) (phase (a-b))

theorem commonTrace_deriv (even : Bool) (a b : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    HasDerivAt (commonTrace even a b t u) (commonResponse even a b t u) 0 := by
  let X := phase (secondPhaseArg even (a-b))
  let Y := phase (a-b)
  let f := fun n (z : ℝ) => diagonalTrace (pair (mesh n) (a+z) ^ counts t n *
    (X * (pair (mesh n) (b+z) ^ counts u n * Y)))
  apply hasDerivAt_of_moving_slopes (f := f)
  · intro z
    let A := rotorArc (r := counts t) ht mesh_limit mesh_pos
      (tendsto_const_nhds (x := a+z)) (counts_clock ht.le)
    let B := rotorArc (r := counts u) hu mesh_limit mesh_pos
      (tendsto_const_nhds (x := b+z)) (counts_clock hu.le)
    exact endpoint_limit A B (Insertion.of_phase (tendsto_const_nhds
      (x := secondPhaseArg even (a-b)))) (Insertion.of_phase (tendsto_const_nhds (x := a-b)))
  · intro k hk c hc
    have hx : Strong (fun _ => X) X := Strong.of_norm tendsto_const_nhds
    have hy : Strong (fun _ => Y) Y := Strong.of_norm tendsto_const_nhds
    refine arc_trace_slope_limit (X := fun _ _ => X) (Y := fun _ => Y)
      (r := counts t ∘ k) (s := counts u ∘ k) ht hu (mesh_limit.comp hk)
      (hk.eventually mesh_pos) (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
      ((counts_clock ht.le).comp hk) ((counts_clock hu.le).comp hk) hc hx hx ?_ hy
    simp only [fieldSlope, sub_self, smul_zero]
    exact Strong.of_norm tendsto_const_nhds

variable {N m : ℕ → ℕ} {δ a b h : ℕ → ℝ} {a₀ b₀ t u x ξ h₀ : ℝ} {even : Bool}

private theorem join_strong (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (he : ∀ᶠ n in atTop, evenMark (m n) = even)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Strong (fun n => vertexJoin (m n) (δ n) (a n + c n) (b n + c n))
      (phase (secondPhaseArg even (a₀-b₀))) := by
  have h₁ := ha.add hc
  have h₂ := hb.add hc
  rw [add_zero] at h₁ h₂
  have hi := vertexJoin_limit hd hp h₁ h₂ he
  exact ⟨⟨1,hi.bound⟩,hi.strong⟩

private theorem vertexTrace_eq_pairs (N m : ℕ) {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4)
    (a b z : ℝ) :
    vertexTrace N m d (a+z) (b+z) =
      diagonalTrace (pair d (a+z) ^ (m/2) *
        (vertexJoin m d (a+z) (b+z) * (pair d (b+z) ^ ((N-m)/2) * phase (a-b)))) := by
  simp only [vertexTrace, vertexPair, vertexForward, fullStep_eq_step d hd, neg_neg,
    pair, add_sub_add_right_eq_sub]

/-- The finite derivative converges to the integrated potential
insertion. The arc fields are independent and may vary with N. -/
theorem vertexTrace_deriv_limit
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((pairs m n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((pairs (N-m) n:ℝ)*(δ n)^2)) atTop (𝓝 u)) :
    Tendsto (fun n => deriv (fun z : ℝ => vertexTrace (N n) (m n) (δ n) (a n+z) (b n+z)) 0)
      atTop (𝓝 (commonResponse even a₀ b₀ t u)) := by
  refine deriv_limit_of_moving_slopes ?_ ?_
  · filter_upwards [hN.eventually (eventually_ge_atTop 6), he, hle, hp,
      hd.eventually_lt_const Real.pi_pos] with n h6 hn hl h₁ h₂
    exact (vertexTrace_hasDerivAt _ _ _ _ _ north ⟨h₁,h₂⟩ hn h6 hl).differentiableAt
  · intro c hc
    have hy := Insertion.of_phase (ha.sub hb)
    have hv := arc_trace_slope_limit
      (X := fun n z => vertexJoin (m n) (δ n) (a n+z) (b n+z))
      (Y := fun n => phase (a n-b n)) ht hu hd hp ha hb hr hs hc
      (join_strong hd hp ha hb hpar (tendsto_const_nhds (x := 0)))
      (join_strong hd hp ha hb hpar (tendsto_nhdsWithin_iff.mp hc).1)
      (join_slope_limit hd hp hc m a b) ⟨⟨1,hy.bound⟩,hy.strong⟩
    refine hv.congr' ?_
    filter_upwards [hp, hd.eventually_le_const (by positivity : 0 < Real.pi / 4)] with n hn hm
    simp only [vertexTrace_eq_pairs _ _ ⟨hn,hm⟩, pairs, Pi.sub_apply]

end Pendulum.Spherical
