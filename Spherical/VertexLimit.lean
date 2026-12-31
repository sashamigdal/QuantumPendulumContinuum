module

public import Spherical.Endpoint
public import Spherical.Rotor
public import Spherical.VertexPath
public import Spherical.GeometricLimit

/-!
# Continuum limit of the vertex hairpin

The two marked vertices retain endpoint phases. The sign at the second
mark is negative for even separation and positive for odd separation.
For the odd branch the two spare steps converge strongly to the identity
on opposite sides of the surviving phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- At the first mark the limiting exponent is i z times the polar height. -/
def vertexZ (x h : ℝ) := h / (4*x*(1-x))

/-- Phase arguments use half-angle units. -/
def secondPhaseArg (even : Bool) (d : ℝ) := if even then -d else d

def evenMark (m : ℕ) : Bool := decide (m%2 = 0)

/-- Trace of E₀ Kₓ Eₘ Kᵧ with the parity of the separation specified by even. -/
def vertexHeatTrace (even : Bool) (x ξ h : ℝ) : ℂ :=
  let d := 2 * vertexZ x h
  form (phase d * rotor (h/(2*x)) (ξ^2*x))
    (phase (secondPhaseArg even d) * rotor (-h/(2*(1-x))) (ξ^2*(1-x)))

theorem vertexZ_eq {x : ℝ} (hx : 0 < x) (hy : x < 1) (h : ℝ) :
    h / (2*x) - -h / (2*(1-x)) = 2 * vertexZ x h := by
  have h' := sub_pos.mpr hy
  unfold vertexZ
  field_simp
  ring

private theorem forward_limit {δ a : ℕ → ℝ} {a₀ : ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) :
    Insertion (fun n => vertexForward (δ n) (a n)) 1 := by
  have hu := Insertion.of_phase ha
  have hv := Insertion.of_phase ha.neg
  have ht : Insertion (fun n => step (δ n)) 1 :=
    ⟨(step_mark _ hd).bound, (step_mark _ hd).strong⟩
  have he := (hu.mul ht).mul hv
  simp only [mul_one, phase_cancel] at he
  refine he.congr ?_
  filter_upwards [hp, hd.eventually_lt_const (show 0 < Real.pi / 4 by positivity)] with n hn hs
  rw [vertexForward, fullStep_eq_step _ ⟨hn,hs.le⟩]

theorem vertexJoin_limit {m : ℕ → ℕ} {δ a b : ℕ → ℝ} {a₀ b₀ : ℝ} {even : Bool}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (he : ∀ᶠ n in atTop, evenMark (m n) = even) :
    Insertion (fun n => vertexJoin (m n) (δ n) (a n) (b n))
      (phase (secondPhaseArg even (a₀-b₀))) := by
  cases even with
  | true =>
    rw [secondPhaseArg, ite_eq_left rfl, neg_sub]
    refine (Insertion.of_phase (hb.sub ha)).congr ?_
    filter_upwards [he] with n hn
    unfold evenMark at hn
    rw [vertexJoin, hn, ite_eq_left rfl]
  | false =>
    have h := ((forward_limit hd hp ha).mul (Insertion.of_phase (ha.sub hb))).mul
      (forward_limit hd hp hb.neg)
    rw [one_mul, mul_one] at h
    refine h.congr ?_
    filter_upwards [he] with n hn
    unfold evenMark at hn
    rw [vertexJoin, hn, ite_eq_right (by decide)]

private theorem vertexPair_eq (δ b : ℕ → ℝ) (n : ℕ)
    (hd : 0 < δ n ∧ δ n ≤ Real.pi/4) :
    vertexPair (δ n) (b n) = fieldPair δ b n := by
  simp only [vertexPair, vertexForward, neg_neg, fullStep_eq_step _ hd]
  rfl

theorem marks_interior {N m : ℕ → ℕ} {x : ℝ}
    (hN : Tendsto N atTop atTop) (hx : 0 < x) (hy : x < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 0 < m n ∧ m n < N n := by
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hm.eventually_const_lt hx,
    hm.eventually_lt_const hy] with n hn h₁ h₂
  have hp : (0:ℝ) < N n := by exact_mod_cast hn
  have hp₁ : (0:ℝ) < m n := by simpa using (lt_div_iff₀ hp).mp h₁
  have hp₂ : (m n:ℝ) < N n := by simpa using (div_lt_iff₀ hp).mp h₂
  exact ⟨by exact_mod_cast hp₁, by exact_mod_cast hp₂⟩

/-- The endpoint phase corollary. The separation fraction lies strictly
inside (0,1), so the restrictions on the two finite arc lengths hold
eventually as consequences of the scaling. -/
theorem vertex_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => vertexWalk (N n) (m n) (Real.pi-δ n) (h n)) atTop
      (𝓝 (vertexHeatTrace even x ξ h₀)) := by
  have hi := marks_interior hN hx hy hm
  have hy' : 0 < 1 - x := sub_pos.mpr hy
  have hm' : Tendsto (fun n => ((N-m) n : ℝ) / N n) atTop (𝓝 (1-x)) :=
    complement_fraction hN (hi.mono fun _ h' => h'.2.le) hm
  obtain ⟨hd, _, c₁⟩ := arc_scaling hN hx hξ hm hs
  have c₂ := (arc_scaling hN hy' hξ hm' hs).2.2
  have hp : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [hs.eventually_const_lt hξ] with n hn
    exact pos_of_mul_pos_right hn (Real.sqrt_nonneg _)
  have hb₁ := field_limit hN hx hm hd hh
  have hb₂ : Tendsto (field N (N-m) δ (-h)) atTop (𝓝 (-h₀ / (2*(1-x)))) :=
    field_limit hN hy' hm' hd hh.neg
  obtain ⟨A,hA,hr,hk⟩ := rotor_arcs (r := pairs m)
    (show 0 < ξ^2*x by positivity) hd hp hb₁ c₁
  obtain ⟨B,hB,hr',hk'⟩ := rotor_arcs (r := pairs (N-m))
    (show 0 < ξ^2*(1-x) by positivity) hd hp hb₂ c₂
  have ht := endpoint_limit A B (vertexJoin_limit hd hp hb₁ hb₂ hpar)
    (Insertion.of_phase (hb₁.sub hb₂))
  simp only [hA,hB,hr,hr',hk,hk',vertexZ_eq hx hy h₀] at ht
  refine ht.congr' ?_
  filter_upwards [he,hi,hN.eventually (eventually_ge_atTop 6),hp,
    hd.eventually_lt_const (show 0 < Real.pi / 4 by positivity)] with n hev hm' h6 hpos hsmall
  have hl : 0 < δ n ∧ δ n ≤ Real.pi/4 := ⟨hpos,hsmall.le⟩
  rw [vertexWalk_trace _ _ _ _ ⟨hpos, by linarith [Real.pi_pos]⟩ hev h6 hm'.1 hm'.2,
    vertexTrace, ← vertexPair_eq δ _ n hl, ← vertexPair_eq δ _ n hl, coupling_slow, coupling_slow]
  rfl

theorem vertexHeatTrace_class (even : Bool) {x ξ : ℝ} (h : ℝ)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    TraceClass (phase (2 * vertexZ x h) * rotor (h/(2*x)) (ξ^2*x) *
      (phase (secondPhaseArg even (2 * vertexZ x h)) * rotor (-h/(2*(1-x))) (ξ^2*(1-x)))) := by
  have hy' := sub_pos.mpr hy
  exact ⟨_,_, ((rotor_hs _ (show 0 < ξ^2*x by positivity)).1.left _),
    ((rotor_hs _ (show 0 < ξ^2*(1-x) by positivity)).1.left _),rfl⟩

theorem vertex_normalization {N m : ℕ → ℕ} {δ : ℕ → ℝ} {x ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ)) :
    Tendsto (fun n => vertexWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (heatTrace calculus rotor x ξ 0)) := by
  refine (geometric_limit hN he hx hy hξ hm hs (tendsto_const_nhds (x := (0:ℝ)))).2.1.congr' ?_
  filter_upwards [marks_interior hN hx hy hm] with n hi
  rw [vertexWalk_zero _ _ _ hi.1 hi.2, midpointWalk_zero _ _ _ hi.1 hi.2]

/-- Normalized vertex expectation for a fixed separation parity. -/
theorem vertex_ratio_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ} {even : Bool}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hpar : ∀ᶠ n in atTop, evenMark (m n) = even)
    (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => vertexWalk (N n) (m n) (Real.pi-δ n) (h n) /
      vertexWalk (N n) (m n) (Real.pi-δ n) 0) atTop
      (𝓝 (vertexHeatTrace even x ξ h₀ / heatTrace calculus rotor x ξ 0)) :=
  (vertex_limit hN he hpar hx hy hξ hm hs hh).div
    (vertex_normalization hN he hx hy hξ hm hs) (heatTrace_ne_zero rotor rotor_zero hx hy hξ)

end Pendulum.Spherical
