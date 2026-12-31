module

public import Spherical.TiltResponse

/-!
# The differentiated trace for an arbitrary common direction

Splitting a positive heat time into halves first gives continuity
in Hilbert–Schmidt norm. Splitting it once more makes the trace
continuous against a convergent difference quotient. The resulting
derivative inserts the projected field separately on the two arcs.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

private theorem tilt_class (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 < t) :
    TraceClass (tiltedRotor e a t z) := by
  have h := (tiltedRotor_hs e a z (half_pos ht)).1
  exact ⟨_,_,h,h,by rw [← tiltedRotor_add _ _ _ (half_pos ht).le (half_pos ht).le,add_halves]⟩

variable {c : ℕ → ℝ}

private theorem hs_square {X : ℕ → Op} {V : Op} {C : ℝ}
    (hx : Tendsto X atTop (𝓝 V)) (hv : HS V)
    (hb : ∀ n, HS (X n) ∧ hsNorm (X n) ≤ C) :
    Tendsto (fun n => hsNorm (X n * X n - V * V)) atTop (𝓝 0) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hx
  have hh := (h.mul_const C).add (h.const_mul (hsNorm V))
  rw [zero_mul,mul_zero,add_zero] at hh
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hh
  have hm := (((hb n).1.left (X n-V)).sub_estimate (hv.right (V-X n))).2
  have he : (X n-V)*X n - V*(V-X n) = X n*X n - V*V := by
    rw [sub_mul,mul_sub,sub_sub_sub_cancel_right]
  rw [he] at hm
  refine hm.trans (add_le_add (((hb n).1.leftBound _).trans
    (mul_le_mul_of_nonneg_left (hb n).2 (norm_nonneg _))) ?_)
  have hs := hv.rightBound (V-X n)
  rw [norm_sub_rev V (X n)] at hs
  exact hs

private theorem tilt_hs_cont (e : Point) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => hsNorm (tiltedRotor e a t (c n) - rotor a t)) atTop (𝓝 0) := by
  have h := hs_square (X := fun n => tiltedRotor e a (t/2) (c n))
    ((tiltedRotor_continuousAt e a (half_pos ht).le).tendsto.comp hc)
    (tiltedRotor_hs e a 0 (half_pos ht)).1 (fun n => tiltedRotor_hs e a (c n) (half_pos ht))
  simpa only [← tiltedRotor_add _ _ _ (half_pos ht).le (half_pos ht).le,add_halves,
    tiltedRotor_zero,← rotor_add _ (half_pos ht).le (half_pos ht).le] using h

private theorem tilt_trace_cont (e : Point) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (hc : Tendsto c atTop (𝓝 0)) {X : ℕ → Op} {V : Op} (hx : Tendsto X atTop (𝓝 V)) :
    Tendsto (fun n => diagonalTrace (tiltedRotor e a t (c n) * X n)) atTop
      (𝓝 (diagonalTrace (rotor a t * V))) := by
  have h := tilt_hs_cont e a (half_pos ht) hc
  have hs := weak_insertion_limit
    (.of_forall fun n => (tiltedRotor_hs e a (c n) (half_pos ht)).1)
    (.of_forall fun n => tiltedRotor_hs e a (c n) (half_pos ht))
    (rotor_hs _ (half_pos ht)).1 (rotor_hs _ (half_pos ht)).1 h h
    (X := fun _ => 1) (U := 1) (.of_forall fun _ => le_rfl)
    (fun _ _ => tendsto_const_nhds) (Strong.of_norm hx)
  simpa only [mul_one, ← tiltedRotor_add _ _ _ (half_pos ht).le (half_pos ht).le,
    ← rotor_add _ (half_pos ht).le (half_pos ht).le,add_halves] using hs

def tiltTraceResponse (e : Point) (a b t u : ℝ) (X Y : Op) : ℂ :=
  diagonalTrace (rotor b u * (Y * (tiltResponse e a t * X))) +
  diagonalTrace (rotor a t * (X * (tiltResponse e b u * Y)))

theorem tilt_trace_deriv (e : Point) (X Y : Op) (a b : ℝ) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) :
    HasDerivAt (fun z => diagonalTrace (tiltedRotor e a t z * X * tiltedRotor e b u z * Y))
      (tiltTraceResponse e a b t u X Y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_seq_tendsto]
  intro c hc
  have h₁ : Tendsto (fieldSlope (tiltedRotor e a t)) (𝓝[≠] 0)
      (𝓝 (tiltResponse e a t)) := by
    simpa only [zero_add] using! (tiltedRotor_deriv e a ht.le).tendsto_slope_zero
  have h₂ : Tendsto (fieldSlope (tiltedRotor e b u)) (𝓝[≠] 0)
      (𝓝 (tiltResponse e b u)) := by
    simpa only [zero_add] using! (tiltedRotor_deriv e b hu.le).tendsto_slope_zero
  have hA := tilt_trace_cont e b hu (tendsto_nhdsWithin_iff.mp hc).1
    (((h₁.comp hc).mul_const X).const_mul Y)
  have hB := tilt_trace_cont e a ht (tendsto_const_nhds (x := 0))
    (((h₂.comp hc).mul_const Y).const_mul X)
  refine (hA.add hB).congr' (.of_forall fun n => ?_)
  have h := field_trace_increment (tiltedRotor e a t) (fun _ => X) (tiltedRotor e b u) Y (c n)
    (tilt_class e a 0 ht) (tilt_class e b (c n) hu)
  have hz : fieldSlope (fun _ => X) (c n) = 0 := by simp [fieldSlope]
  rw [hz,zero_mul,mul_zero,show diagonalTrace 0 = 0 by simp [diagonalTrace],add_zero] at h
  simpa only [Function.comp_apply,zero_add,mul_assoc] using h.symm

theorem tiltHeatTrace_deriv (even : Bool) (e : Point) (X Y : Op) (a b : ℝ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    HasDerivAt (tiltHeatTrace even e X Y a b t u)
      (tiltTraceResponse e a b t u (secondFieldMark even X (a-b)) (Y * phase (a-b))) 0 :=
  tilt_trace_deriv e _ _ a b ht hu

end Pendulum.Spherical
