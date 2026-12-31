module

public import Spherical.TiltVariation

/-!
# Two spherical arcs with a common real vector source

The tilted fields need not point in the same direction. Each arc
has a limiting heat operator with the squared projected field in its
potential. Only the unshifted field difference enters the two marks.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

variable {δ a b : ℕ → ℝ} {a₀ b₀ t u : ℝ}

/-- The one-arc convergence in Hilbert–Schmidt norm for any real tilt.
The bound on the finite powers does not depend on the source. -/
theorem tilt_block {r : ℕ → ℕ} (e : Point) (z : ℝ) (ht : 0 < t)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀))
    (hr : Tendsto (fun n => 2 * ((r n:ℝ)*(δ n)^2)) atTop (𝓝 t)) :
    HS (tiltedRotor e a₀ t z) ∧
    (∀ᶠ n in atTop, HS (tiltPair e (δ n) (a n) z ^ r n) ∧
      hsNorm (tiltPair e (δ n) (a n) z ^ r n) ≤ smoothingBound t) ∧
    Tendsto (fun n => hsNorm (tiltPair e (δ n) (a n) z ^ r n - tiltedRotor e a₀ t z))
      atTop (𝓝 0) := by
  let P := fun n => tiltPair e (δ n) (a n) z
  let Q := fun n => (2*(δ n)^2)⁻¹ • (P n - step (δ n)^2)
  have hq := tilt_quotient_limit e z hd hp ha
  obtain ⟨C,hC⟩ := hq.bound
  have hdec : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2*(δ n)^2) • Q n := by
    filter_upwards [hp] with n hn
    rw [show Q n = _ from rfl, smul_inv_smul₀ (by positivity : 2*(δ n)^2 ≠ 0), add_sub_cancel]
  have hl (v : Modes) : Tendsto (fun n => (P n ^ r n) v) atTop (𝓝 (tiltedRotor e a₀ t z v)) :=
    dysonOp_strong hd hp (.of_forall fun n => tiltPair_norm _ _ _ _) hC hdec hq.point ht.le
      (r := r) (hr.congr' (.of_forall fun _ => by ring)) v
  have hs : ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
      HS (P n ^ j) ∧ hsNorm (P n ^ j) ≤ smoothingBound t := by
    have h := arc_smoothing ht hd hp hr
      (U := fun n => tiltPhase e (a n) z) (V := fun n => tiltPhase e (-(a n)) (-z))
      (.of_forall fun _ => (tiltPhase_norm _ _ _).le)
      (.of_forall fun _ => (tiltPhase_norm _ _ _).le)
    simpa only [P,tiltPair,tiltForward,neg_neg,gaugedPair] using h
  have hs' := hs.mono fun n hn => hn (r n) (by omega)
  have hk := (strong_hs hs' hl).1
  refine ⟨hk,hs',?_⟩
  let A : Arc calculus :=
    { P := P
      R := fun n => step (δ n)^2
      r := r
      τ := fun n => (δ n)^2
      K := tiltedRotor e a₀ t z
      a := t/4
      b := t
      c := 2*|C|
      g := gap
      M := smoothingBound t
      ha := by positivity
      hc := by positivity
      hg := gap_pos
      hM := (smoothingBound_pos ht).le
      large := pairs_grow ht hd hr
      scale := by
        filter_upwards [hr.eventually_const_le (show t/2 < t by linarith),
          hr.eventually_le_const (show t < 2*t by linarith)] with n h₁ h₂
        exact ⟨sq_nonneg _,by linarith,by linarith⟩
      pair := by
        filter_upwards [hC,hdec] with n hn he
        refine ⟨tiltPair_norm _ _ _ _,power_bound (step_norm _) _,?_⟩
        rw [he,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
        change ‖Q n‖ ≤ C at hn
        linarith [mul_le_mul_of_nonneg_left (hn.trans (le_abs_self C)) (sq_nonneg (δ n))]
      free := step_free δ hd hp
      smoothing := hs
      heat := hk
      test := fun i =>
        { v := fun n j => (P n ^ j) (basis i)
          d := fun _ => 0
          initial := fun _ => by rw [pow_zero]; rfl
          localError := .of_forall fun n j _ => by
            rw [pow_succ',mul_apply_eq_comp,sub_self,norm_zero]
          small := by simp
          endTime := hl _ } }
  exact Pendulum.block A

private theorem tiltForward_limit (e : Point) (z : ℝ)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 a₀)) :
    Strong (fun n => tiltForward e (δ n) (a n) z) 1 := by
  have h : Strong (fun n => step (δ n)) 1 := ⟨⟨1,(step_mark δ hd).bound⟩,(step_mark δ hd).strong⟩
  have hv := ((Strong.of_norm (tiltPhase_limit e z ha)).mul h).mul
    (Strong.of_norm (tiltPhase_limit e (-z) ha.neg))
  rw [mul_one,tiltPhase_inv] at hv
  exact hv

theorem tiltTrace_limit {N m : ℕ → ℕ} (even : Bool) (e : Point) (X Y : Op) (z : ℝ)
    (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((pairs m n:ℝ)*(δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((pairs (N-m) n:ℝ)*(δ n)^2)) atTop (𝓝 u)) :
    Tendsto (fun n => tiltTrace even e X Y (N n) (m n) (δ n) (a n) (b n) z)
      atTop (𝓝 (tiltHeatTrace even e X Y a₀ b₀ t u z)) := by
  obtain ⟨hk,h₁,hA⟩ := tilt_block e z ht hd hp ha hr
  obtain ⟨hl,h₂,hB⟩ := tilt_block e z hu hd hp hb hs
  have hy := Strong.of_norm ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb)).const_mul Y)
  have hx : Strong (fun n => tiltJoin even e X (δ n) (a n) (b n) z)
      (secondFieldMark even X (a₀-b₀)) := by
    have hx' : Strong (fun n => secondFieldMark even X (a n-b n)) (secondFieldMark even X (a₀-b₀)) := by
      unfold secondFieldMark secondPhaseArg
      cases even
      · exact Strong.of_norm
          ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb)).const_mul _)
      · exact Strong.of_norm
          ((phase_continuous.continuousAt.tendsto.comp (ha.sub hb).neg).const_mul _)
    cases even
    · simpa only [mul_one,one_mul] using!
        ((tiltForward_limit e z hd ha).mul hx').mul (tiltForward_limit e (-z) hd hb.neg)
    · exact hx'
  obtain ⟨_,hC⟩ := hx.bound
  exact weak_insertion_limit (h₁.mono fun _ h => h.1) h₂ hk hl hA hB hC
    (fun _ w => tendsto_const_nhds.inner (hx.point w)) hy

end Pendulum.Spherical
