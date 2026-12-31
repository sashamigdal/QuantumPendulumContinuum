module

public import Spherical.Limit
public import Spherical.Cyclic

/-!
# Strongly convergent insertions on two arcs

A mark can carry a nontrivial phase in the limit. Strong convergence of
a contractive insertion suffices because each positive-time arc provides
a Hilbert–Schmidt factor. This also treats a spare step on each side
of the second mark.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap

structure Insertion (X : ℕ → Op) (U : Op) : Prop where
  bound : ∀ᶠ n in atTop, ‖X n‖ ≤ 1
  strong : ∀ v : Modes, Tendsto (fun n => X n v) atTop (𝓝 (U v))

namespace Insertion
variable {X Y : ℕ → Op} {U V : Op}

theorem mul (hx : Insertion X U) (hy : Insertion Y V) :
    Insertion (fun n => X n * Y n) (U*V) where
  bound := by
    filter_upwards [hx.bound,hy.bound] with n h g
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) g).trans h)
  strong v := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hy.strong v)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hx.strong (V v)))
    rw [zero_add] at h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [hx.bound] with n hn
    refine (triangle _ (X n (V v)) _).trans (add_le_add ?_ le_rfl)
    rw [mul_apply_eq_comp, ← map_sub]
    exact contraction hn _

theorem congr (hx : Insertion X U) (h : X =ᶠ[atTop] Y) : Insertion Y U where
  bound := (h.and hx.bound).mono fun _ hn => hn.1 ▸ hn.2
  strong v := (hx.strong v).congr' (h.mono fun _ hxy => congrArg (fun T : Op => T v) hxy)

theorem of_phase {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Insertion (fun n => phase (a n)) (phase a₀) :=
  ⟨.of_forall fun _ => (phase_norm _).le, phase_limit ha⟩

theorem on_fixed (hx : Insertion X U) {K : Op} (hk : HS K) :
    Tendsto (fun n => hsNorm ((U-X n) * K)) atTop (𝓝 0) := by
  let f := fun n i => ‖((U-X n) * K) (basis i)‖^2
  have hd : Summable (fun i => (‖U‖+1)^2 * ‖K (basis i)‖^2) :=
    (show Summable (fun i => ‖K (basis i)‖^2) from hk).mul_left _
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hd
    (by
      intro i
      have ht := (tendsto_const_nhds (x := U (K (basis i)))).sub (hx.strong (K (basis i)))
      simpa [f,mul_apply_eq_comp] using ht.norm.pow 2)
    (by
      filter_upwards [hx.bound] with n hn i
      unfold f
      rw [mul_apply_eq_comp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((U-X n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add le_rfl hn)) (norm_nonneg _))) 2)
  simpa [f,hsNorm] using h.sqrt

private lemma perturb {P K : Op} (hp : HS P) (hk : HS K) (L R : Op) (hn : ‖L‖ ≤ 1) :
    hsNorm (L * P - R * K) ≤ hsNorm (P-K) + hsNorm ((R-L) * K) := by
  have he := hp.closedSub hk
  have hb := ((he.left L).sub_estimate (hk.left (R-L))).2
  have e : L * (P-K) - (R-L) * K = L * P - R * K := by
    rw [mul_sub, sub_mul, sub_sub_sub_cancel_right]
  rw [e] at hb
  have h1 : hsNorm (L * (P-K)) ≤ hsNorm (P-K) :=
    (he.leftBound L).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hn)
  exact hb.trans (add_le_add h1 le_rfl)

theorem on_arc (hx : Insertion X U) (A : Arc calculus) :
    Tendsto (fun n => hsNorm (X n * A.P n ^ A.r n - U * A.K)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => hsNorm (A.P n ^ A.r n - A.K)) atTop (𝓝 0) := block A
  have ht := hb.add (hx.on_fixed (K := A.K) A.heat)
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ ht
  filter_upwards [hx.bound,A.smoothing] with n hn hs
  have hp : HS (A.P n ^ A.r n) := (hs (A.r n) (by omega)).1
  exact perturb hp (K := A.K) A.heat (X n) U hn

theorem arc_bound (hx : Insertion X U) (A : Arc calculus) :
    ∀ᶠ n in atTop, HS (X n * A.P n ^ A.r n) ∧ hsNorm (X n * A.P n ^ A.r n) ≤ A.M := by
  filter_upwards [hx.bound,A.smoothing] with n hn hs
  obtain ⟨h,hb⟩ := hs (A.r n) (by omega)
  have hp : HS (A.P n ^ A.r n) := h
  exact ⟨hp.left _, (hp.leftBound _).trans
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hn).trans hb)⟩

end Insertion

/-- Two marked arcs with the last insertion brought to the front by cyclicity. -/
theorem endpoint_limit (A B : Arc calculus) {X Y : ℕ → Op} {U V : Op}
    (hx : Insertion X U) (hy : Insertion Y V) :
    Tendsto (fun n => diagonalTrace (A.P n ^ A.r n * (X n * (B.P n ^ B.r n * Y n))))
      atTop (𝓝 (form (V * A.K) (U * B.K))) := by
  have ht : Tendsto (fun n => form (Y n * A.P n ^ A.r n) (X n * B.P n ^ B.r n))
      atTop (𝓝 (form (V * A.K) (U * B.K))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := ((hy.on_arc A).mul_const B.M).add ((hx.on_arc B).const_mul (hsNorm (V * A.K)))
    simp only [zero_mul,mul_zero,zero_add] at hh
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hy.arc_bound A,hx.arc_bound B] with n ha hb
    have h1 := (show HS A.K from A.heat).left V
    have h2 := (show HS B.K from B.heat).left U
    refine (triangle _ (form (V * A.K) (X n * B.P n ^ B.r n)) _).trans (add_le_add ?_ ?_)
    · rw [← ha.1.subL h1 hb.1]
      exact ((ha.1.closedSub h1).schwarz hb.1).trans
        (mul_le_mul_of_nonneg_left hb.2 (Real.sqrt_nonneg _))
    · rw [← h1.subR hb.1 h2]
      exact h1.schwarz (hb.1.closedSub h2)
  apply ht.congr'
  filter_upwards [A.smoothing, hx.arc_bound B] with n ha hb
  have hp : HS (A.P n ^ A.r n) := (ha (A.r n) (by omega)).1
  have htc : TraceClass (A.P n ^ A.r n * (X n * B.P n ^ B.r n)) :=
    ⟨_,_,hp,hb.1,rfl⟩
  have hc := htc.cyclic (Y n)
  rw [← mul_assoc, mul_assoc (A.P n ^ A.r n), mul_assoc (X n)] at hc
  exact hc

end Pendulum.Spherical
