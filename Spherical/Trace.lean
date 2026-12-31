module

public import Spherical.Calculus
public import Spherical.Phase
public import Spherical.FreeOperator
public import Continuum

/-!
# Two arcs with opposite fields and either parity of the separation

The same calculation covers even and odd separations of the marks.
The second arc uses its phase factors in reversed order at the join.
The limiting zero-field trace is nonzero by the constant harmonic.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- The dependence of the two-step product on the angular step and the field. -/
def fieldPair (δ b : ℕ → ℝ) : ℕ → Op :=
  gaugedPair (fun n => step (δ n)) (fun n => phase (b n)) (fun n => phase (-b n))

/-- Midpoint trace for the harmonic realization of the spherical walk.
If m is odd there is a spare step from each arc at the join. -/
def sphericalTrace (N m : ℕ → ℕ) (δ h : ℕ → ℝ) (n : ℕ) : ℂ :=
  let b₁ := field N m δ h
  let b₂ := field N (N-m) δ (-h)
  let X := fun i => phase (b₁ i) * step (δ i) * phase (-b₁ i)
  let Y := fun i => phase (-b₂ i) * step (δ i) * phase (b₂ i)
  form (fieldPair δ b₁ n ^ pairs m n)
    (atJoin (fun i => decide (m i % 2 = 0)) X Y n *
      fieldPair δ b₂ n ^ pairs (N-m) n)

/-- Interface between the single-arc proof and the two-arc trace argument. -/
def RotorArcs (K : ℝ → ℝ → Op) : Prop :=
  ∀ {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}, 0 < t → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < δ n) → Tendsto b atTop (𝓝 b₀) →
    Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t) →
    ∃ A : Arc calculus, A.P = fieldPair δ b ∧ A.r = r ∧ A.K = K b₀ t

theorem phase_limit {b : ℕ → ℝ} {b₀ : ℝ} (hb : Tendsto b atTop (𝓝 b₀))
    (x : Modes) : Tendsto (fun n => phase (b n) x) atTop (𝓝 (phase b₀ x)) := by
  have hf : Continuous (fun a : ℝ => phase a x) := phase_continuous.clm_apply continuous_const
  exact (hf.tendsto _).comp hb

/-- First-arc gauge with the outer positive half-phase. -/
def firstGauge {b : ℕ → ℝ} {b₀ : ℝ} (hb : Tendsto b atTop (𝓝 b₀)) : Gauge Modes where
  U n := phase (b n)
  V n := phase (-b n)
  outer := Eventually.of_forall fun _ => (phase_norm _).le
  inner := Eventually.of_forall fun _ => (phase_norm _).le
  inverse := Eventually.of_forall fun n x => by
    change (phase (b n) * phase (-b n)) x = x
    rw [phase_cancel]
    rfl
  limit x := ⟨_, phase_limit hb.neg x⟩

/-- Second-arc gauge oriented for its spare step. -/
def secondGauge {b : ℕ → ℝ} {b₀ : ℝ} (hb : Tendsto b atTop (𝓝 b₀)) : Gauge Modes where
  U n := phase (-b n)
  V n := phase (b n)
  outer := Eventually.of_forall fun _ => (phase_norm _).le
  inner := Eventually.of_forall fun _ => (phase_norm _).le
  inverse := Eventually.of_forall fun n x => by
    change (phase (-b n) * phase (b n)) x = x
    have hi := phase_cancel (-b n)
    rw [neg_neg] at hi
    rw [hi]
    rfl
  limit x := ⟨_, phase_limit hb x⟩

/-- Exact identification with the original midpoint trace, including the
orientation of the spare steps when the two separations are odd. -/
theorem sphericalTrace_as_midpoint {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {b₁ b₂ : ℝ}
    (h₁ : Tendsto (field N m δ h) atTop (𝓝 b₁))
    (h₂ : Tendsto (field N (N-m) δ (-h)) atTop (𝓝 b₂)) :
    sphericalTrace N m δ h =
      midpointTrace calculus N m (fun i => step (δ i)) (firstGauge h₁) (secondGauge h₂) :=
  rfl

private theorem zero_fieldPair (δ : ℕ → ℝ) :
    fieldPair δ 0 = fun n => step (δ n)^2 := by
  have hz : phase 0 = 1 := by simp [phase, generator, scale]
  funext n
  simp [fieldPair, gaugedPair, hz, sq]

/-- At zero source the finite numerator is exactly the split free trace. -/
theorem sphericalTrace_zero (N m : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (he : Even (N n)) (hle : m n ≤ N n) :
    sphericalTrace N m δ 0 n = freeTrace calculus N m (fun i => step (δ i)) n := by
  have hz : phase 0 = 1 := by simp [phase, generator, scale]
  have hb (k : ℕ → ℕ) : field N k δ 0 = 0 := by funext i; simp [field]
  rw [freeTrace, pairs, free_split (fun i => step (δ i)) N m n he hle]
  simp only [sphericalTrace, neg_zero, hb, Pi.zero_apply, hz, one_mul, mul_one, zero_fieldPair,
    pairs, Pi.sub_apply, pow_mul]
  rfl

/-- The free denominator is the positive spherical heat trace at time ξ²,
independent of the position x of the split. -/
theorem heatTrace_zero_series (K : ℝ → ℝ → Op)
    (hzero : ∀ {t : ℝ}, 0 < t → K 0 t = heatOp t)
    {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatTrace calculus K x ξ 0 =
      ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (ξ^2) l : ℝ) : ℂ) := by
  have hy' := sub_pos.mpr hy
  have t₁ : 0 < ξ^2*x := by positivity
  have t₂ : 0 < ξ^2*(1-x) := by positivity
  simp only [heatTrace, neg_zero, zero_div, hzero t₁, hzero t₂]
  change form (heatOp (ξ^2*x)) (heatOp (ξ^2*(1-x))) = _
  rw [form_heatOp t₁ t₂, show ξ^2*x + ξ^2*(1-x) = ξ^2 by ring]

theorem heatTrace_ne_zero (K : ℝ → ℝ → Op)
    (hzero : ∀ {t : ℝ}, 0 < t → K 0 t = heatOp t)
    {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatTrace calculus K x ξ 0 ≠ 0 := by
  rw [heatTrace_zero_series K hzero hx hy hξ]
  exact_mod_cast (zero_lt_one.trans_le (free_trace_ge_one (pow_pos hξ 2))).ne'

/-- Assemble both trace limits and their quotient from a single family of
arcs. No positivity, normalization or operator estimates are required of
the input sequences beyond the scaling and parity conditions. -/
theorem trace_of_arcs (K : ℝ → ℝ → Op)
    (hzero : ∀ {t : ℝ}, 0 < t → K 0 t = heatOp t) (hArc : RotorArcs K)
    {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (sphericalTrace N m δ h) atTop (𝓝 (heatTrace calculus K x ξ h₀)) ∧
    Tendsto (freeTrace calculus N m (fun n => step (δ n))) atTop (𝓝 (heatTrace calculus K x ξ 0)) ∧
    (∀ᶠ n in atTop, freeTrace calculus N m (fun i => step (δ i)) n ≠ 0) ∧
    Tendsto (fun n => sphericalTrace N m δ h n / freeTrace calculus N m (fun i => step (δ i)) n)
      atTop (𝓝 (heatTrace calculus K x ξ h₀ / heatTrace calculus K x ξ 0)) := by
  have hy' : 0 < 1 - x := sub_pos.mpr hy
  have hm' : Tendsto (fun n => ((N-m) n : ℝ) / N n) atTop (𝓝 (1-x)) :=
    complement_fraction hN hle hm
  obtain ⟨hd, _, c₁⟩ := arc_scaling hN hx hξ hm hs
  have c₂ := (arc_scaling hN hy' hξ hm' hs).2.2
  have hp : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [hs.eventually_const_lt hξ] with n hn
    exact pos_of_mul_pos_right hn (Real.sqrt_nonneg _)
  have hb₁ := field_limit hN hx hm hd hh
  have hb₂ : Tendsto (field N (N-m) δ (-h)) atTop (𝓝 (-h₀ / (2*(1-x)))) :=
    field_limit hN hy' hm' hd hh.neg
  have t₁ : 0 < ξ^2*x := by positivity
  have t₂ : 0 < ξ^2*(1-x) := by positivity
  let T := fun i => step (δ i)
  let even := fun i => decide (m i % 2 = 0)
  have hz : Tendsto (sphericalTrace N m δ h) atTop (𝓝 (heatTrace calculus K x ξ h₀)) := by
    obtain ⟨A,hA,hr,hk⟩ := hArc (r := pairs m) t₁ hd hp hb₁ c₁
    obtain ⟨B,hB,hr',hk'⟩ := hArc (r := pairs (N-m)) t₂ hd hp hb₂ c₂
    have hlim := two_arcs A B
      (join_limit (step_mark δ hd) (firstGauge hb₁) (secondGauge hb₂) even)
    simp only [word, hA, hB, hr, hr', hk, hk'] at hlim
    exact hlim
  have hw : Tendsto (freeTrace calculus N m T) atTop (𝓝 (heatTrace calculus K x ξ 0)) := by
    obtain ⟨A,hA,hr,hk⟩ := hArc (b := 0) (b₀ := 0) (r := pairs m)
      t₁ hd hp tendsto_const_nhds c₁
    obtain ⟨B,hB,hr',hk'⟩ := hArc (b := 0) (b₀ := 0) (r := pairs (N-m))
      t₂ hd hp tendsto_const_nhds c₂
    have ht := step_mark δ hd
    have hlim := two_arcs A B (either_parity even ht ht)
    simp only [word, hA, hB, hr, hr', hk, hk', zero_fieldPair] at hlim
    simp only [heatTrace, neg_zero, zero_div]
    refine hlim.congr' ?_
    filter_upwards [he, hle] with n hn hmn
    change calculus.form (((T n)^2)^(m n / 2))
      (atJoin even T T n * ((T n)^2)^((N n-m n)/2)) = _
    rw [freeTrace, pairs, ← pow_mul, free_split T N m n hn hmn]
  have h0 := heatTrace_ne_zero K hzero hx hy hξ
  exact ⟨hz, hw, hw.eventually (eventually_ne_nhds h0), hz.div hw h0⟩

end Pendulum.Spherical
