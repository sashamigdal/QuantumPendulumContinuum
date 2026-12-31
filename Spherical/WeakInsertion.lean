module

public import Spherical.Cyclic
public import Spherical.Rotor

/-!
# A weak and a strong insertion

Cyclicity places the strongly convergent insertion on the left of a
Hilbert–Schmidt factor. Its action then converges in Hilbert–Schmidt
norm. After freezing the two arcs the remaining trace is an absolutely
convergent sum of matrix coefficients of the weak insertion.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {X Y : ℕ → Op} {U V : Op}

/-- Convergence of a weakly varying insertion between two fixed
Hilbert–Schmidt operators. -/
theorem HS.weak_form {A B : Op} (ha : HS A) (hb : HS B)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖X n‖ ≤ C)
    (hx : ∀ v w : Modes, Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, U w⟫_ℂ)) :
    Tendsto (fun n => form A (X n * B)) atTop (𝓝 (form A (U * B))) := by
  have h₁ : Summable (fun i => ‖ContinuousLinearMap.adjoint A (basis i)‖^2) := ha.adjoint
  have h₂ : Summable (fun i => ‖B (basis i)‖^2) := hb
  unfold form
  simp only [mul_apply_eq_comp, ← adjoint_inner_left A]
  refine tendsto_tsum_of_dominated_convergence ((h₁.add h₂).mul_left C)
    (fun i => hx _ _) ?_
  filter_upwards [hC] with n hn i
  let a := ContinuousLinearMap.adjoint A (basis i)
  let b := B (basis i)
  calc
    ‖⟪a, X n b⟫_ℂ‖ ≤ ‖a‖ * ‖X n b‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (C * ‖b‖) :=
      mul_le_mul_of_nonneg_left ((X n).le_of_opNorm_le hn b) (norm_nonneg _)
    _ = C * (‖a‖ * ‖b‖) := mul_left_comm _ _ _
    _ ≤ C * (‖a‖^2 + ‖b‖^2) := by
      apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans hn)
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- A bounded strongly convergent family acts continuously on the left
of the Hilbert–Schmidt ideal. -/
theorem Strong.on_hs (hy : Strong Y V) {A : Op} (ha : HS A) :
    Tendsto (fun n => hsNorm ((V-Y n) * A)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hy.bound
  let f := fun n i => ‖((V-Y n) * A) (basis i)‖^2
  have hd : Summable (fun i => (‖V‖+C)^2 * ‖A (basis i)‖^2) :=
    (show Summable (fun i => ‖A (basis i)‖^2) from ha).mul_left _
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hd
    (by
      intro i
      have ht := (tendsto_const_nhds (x := V (A (basis i)))).sub (hy.point (A (basis i)))
      simpa [f,mul_apply_eq_comp] using ht.norm.pow 2)
    (by
      filter_upwards [hC] with n hn i
      unfold f
      rw [mul_apply_eq_comp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((V-Y n).le_of_opNorm_le ((norm_sub_le _ _).trans (add_le_add le_rfl hn)) _) 2)
  simpa [f,hsNorm] using h.sqrt

theorem Strong.on_hs_limit (hy : Strong Y V) {A : ℕ → Op} {K : Op}
    (ha : ∀ᶠ n in atTop, HS (A n)) (hk : HS K)
    (ht : Tendsto (fun n => hsNorm (A n - K)) atTop (𝓝 0)) :
    Tendsto (fun n => hsNorm (Y n * A n - V * K)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hy.bound
  have hu := (ht.const_mul C).add (hy.on_hs hk)
  rw [mul_zero, zero_add] at hu
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hu
  filter_upwards [hC,ha] with n hn hp
  have he := hp.closedSub hk
  have hb := ((he.left (Y n)).sub_estimate (hk.left (V-Y n))).2
  have e : Y n * (A n-K) - (V-Y n) * K = Y n * A n - V * K := by
    rw [mul_sub, sub_mul, sub_sub_sub_cancel_right]
  rw [e] at hb
  exact hb.trans (add_le_add ((he.leftBound (Y n)).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))) le_rfl)

private theorem move_right {A B : Op} (ha : HS A) (hb : HS B) (X Y : Op) :
    form (Y * A) (X * B) = diagonalTrace (A * X * B * Y) := by
  have ht : TraceClass (A * (X * B)) := ⟨_,_,ha,hb.left X,rfl⟩
  have hc := ht.cyclic Y
  rw [← mul_assoc Y, ← mul_assoc A] at hc
  exact hc

/-- Two converging Hilbert–Schmidt factors with weak and strong
insertions between them. -/
theorem weak_insertion_limit {A B : ℕ → Op} {K L : Op} {M C : ℝ}
    (ha : ∀ᶠ n in atTop, HS (A n))
    (hb : ∀ᶠ n in atTop, HS (B n) ∧ hsNorm (B n) ≤ M)
    (hk : HS K) (hl : HS L)
    (hA : Tendsto (fun n => hsNorm (A n - K)) atTop (𝓝 0))
    (hB : Tendsto (fun n => hsNorm (B n - L)) atTop (𝓝 0))
    (hC : ∀ᶠ n in atTop, ‖X n‖ ≤ C)
    (hx : ∀ v w : Modes, Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, U w⟫_ℂ))
    (hy : Strong Y V) :
    Tendsto (fun n => diagonalTrace (A n * X n * B n * Y n)) atTop
      (𝓝 (diagonalTrace (K * U * L * V))) := by
  have hk' := hk.left V
  have h₁ := (hy.on_hs_limit ha hk hA).mul_const (C*M)
  have h₂ := (hB.const_mul C).const_mul (hsNorm (V*K))
  have h₃ := tendsto_iff_norm_sub_tendsto_zero.mp (hk'.weak_form hl hC hx)
  have ht := h₁.add (h₂.add h₃)
  simp only [zero_mul,mul_zero,zero_add] at ht
  rw [← move_right hk hl U V]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [ha,hb,hC] with n hn hm hc
  rw [← move_right hn hm.1]
  have hy' := hn.left (Y n)
  have hx' := hm.1.left (X n)
  have hxl := hl.left (X n)
  have hxm := (hm.1.leftBound (X n)).trans
    (mul_le_mul hc hm.2 (Real.sqrt_nonneg _) ((norm_nonneg _).trans hc))
  refine (triangle _ (form (V*K) (X n * B n)) _).trans (add_le_add ?_ ?_)
  · rw [← hy'.subL hk' hx']
    exact ((hy'.closedSub hk').schwarz hx').trans
      (mul_le_mul_of_nonneg_left hxm (Real.sqrt_nonneg _))
  · refine (triangle _ (form (V*K) (X n * L)) _).trans (add_le_add ?_ le_rfl)
    rw [← hk'.subR hx' hxl, ← mul_sub]
    have h := hm.1.closedSub hl
    exact (hk'.schwarz (h.left (X n))).trans (mul_le_mul_of_nonneg_left
      ((h.leftBound (X n)).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _))

/-- The insertion corollary of §S38. The two time scales are strictly
positive. The operator norm bound need only hold eventually. -/
theorem pair_insertion_limit {δ a b : ℕ → ℝ} {r s : ℕ → ℕ} {t u a₀ b₀ : ℝ}
    (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hr : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((s n : ℝ) * (δ n)^2)) atTop (𝓝 u))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ‖X n‖ + ‖Y n‖ ≤ C)
    (hx : ∀ v w : Modes, Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, U w⟫_ℂ))
    (hy : ∀ v : Modes, Tendsto (fun n => Y n v) atTop (𝓝 (V v))) :
    Tendsto (fun n => diagonalTrace
      (pair (δ n) (a n) ^ r n * X n * pair (δ n) (b n) ^ s n * Y n)) atTop
      (𝓝 (diagonalTrace (rotor a₀ t * U * rotor b₀ u * V))) := by
  obtain ⟨C,hC⟩ := hbound
  have hX : ∀ᶠ n in atTop, ‖X n‖ ≤ C :=
    hC.mono fun _ hn => (le_add_of_nonneg_right (norm_nonneg _)).trans hn
  have hY : ∀ᶠ n in atTop, ‖Y n‖ ≤ C :=
    hC.mono fun _ hn => (le_add_of_nonneg_left (norm_nonneg _)).trans hn
  exact weak_insertion_limit ((block_hs ht hd hp ha hr).mono fun _ hn => hn.1)
    ((pair_smooth hu hd hp b hs).mono fun n hn => hn (s n) (by omega))
    (rotor_hs a₀ ht).1 (rotor_hs b₀ hu).1
    (block_limit ht hd hp ha hr) (block_limit hu hd hp hb hs) hX hx ⟨⟨C,hY⟩,hy⟩

/-- Both traces in the insertion corollary are taken on trace-class
operators, eventually for the finite walks. This needs no convergence
hypotheses on the insertions themselves. -/
theorem pair_insertion_class {δ a b : ℕ → ℝ} {r s : ℕ → ℕ} {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))
    (hs : Tendsto (fun n => 2 * ((s n : ℝ) * (δ n)^2)) atTop (𝓝 u))
    (a₀ b₀ : ℝ) (X Y : ℕ → Op) (U V : Op) :
    (∀ᶠ n in atTop, TraceClass
      (pair (δ n) (a n) ^ r n * X n * pair (δ n) (b n) ^ s n * Y n)) ∧
      TraceClass (rotor a₀ t * U * rotor b₀ u * V) := by
  have htcl {P Q : Op} (p : HS P) (q : HS Q) (D E : Op) : TraceClass (P * D * Q * E) :=
    (show TraceClass (P * D * Q) from ⟨_,_,p.right _,q,rfl⟩).right E
  refine ⟨?_, htcl (rotor_hs a₀ ht).1 (rotor_hs b₀ hu).1 U V⟩
  filter_upwards [pair_smooth ht hd hp a hr,pair_smooth hu hd hp b hs] with n h₁ h₂
  exact htcl (h₁ (r n) (by omega)).1 (h₂ (s n) (by omega)).1 _ _

end Pendulum.Spherical
