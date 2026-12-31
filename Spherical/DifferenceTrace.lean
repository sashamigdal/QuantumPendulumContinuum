module

public import Spherical.DifferenceWeak

/-!
# Testing the smoothed difference against a second arc

First truncate only the test operator, using convergence of a finite
number of matrix elements. Its high-degree tail is uniformly small
by the Hilbert–Schmidt bound. The test can then vary in that norm.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap Filter Topology Finset
open scoped InnerProductSpace

private theorem form_low (A B : Op) (k : ℕ) :
    form A (B * lowModes k) = ∑ i ∈ range (k*k), ⟪adjoint A (basis i),B (basis i)⟫_ℂ := by
  unfold form
  rw [tsum_eq_sum (s := range (k*k))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mul_apply_eq_comp, low_basis, ite_eq_left (mem_range.mp hi), adjoint_inner_left]
  · intro i hi
    rw [mul_apply_eq_comp, low_basis, ite_eq_right (mt mem_range.mpr hi), map_zero,
      map_zero, inner_zero_right]

private theorem form_tail {A B : Op} (ha : HS A) (hb : HS B) (k : ℕ) :
    ‖form A B - form A (B * lowModes k)‖ ≤ hsNorm A * hsNorm (B * (1-lowModes k)) := by
  rw [← ha.subR hb (HS.truncated B k).1]
  have h := ha.schwarz (hb.tail k)
  rw [mul_sub,mul_one] at h ⊢
  exact h

/-- Weak Hilbert–Schmidt convergence in the trace pairing. -/
theorem form_limit_of_adjoint {X : ℕ → Op} {L B : Op} {M : ℝ}
    (hx : ∀ᶠ n in atTop, HS (X n) ∧ hsNorm (X n) ≤ M) (hl : HS L)
    (h : Strong (fun n => adjoint (X n)) (adjoint L)) (hb : HS B) :
    Tendsto (fun n => form (X n) B) atTop (𝓝 (form L B)) := by
  have ht := hb.vanish.const_mul (M + hsNorm L)
  rw [mul_zero] at ht
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const (half_pos he)).exists
  have hc : Tendsto (fun n => form (X n) (B * lowModes k)) atTop (𝓝 (form L (B * lowModes k))) := by
    simp only [form_low]
    exact tendsto_finsetSum _ fun i _ => (h.point _).inner tendsto_const_nhds
  filter_upwards [hx,Metric.tendsto_nhds.mp hc _ (half_pos he)] with n hn hn'
  rw [dist_eq_norm] at hn' ⊢
  have h₁ := (form_tail hn.1 hb k).trans (mul_le_mul_of_nonneg_right hn.2 (Real.sqrt_nonneg _))
  have h₂ := form_tail hl hb k
  rw [norm_sub_rev] at h₂
  apply lt_of_le_of_lt (triangle _ (form (X n) (B * lowModes k)) _)
  apply lt_of_le_of_lt (add_le_add h₁ (triangle _ (form L (B * lowModes k)) _))
  linarith only [h₂,hk,hn']

/-- The dual test may itself converge in Hilbert–Schmidt norm. -/
theorem form_limit_of_adjoint_vary {X Y : ℕ → Op} {L B : Op} {M : ℝ}
    (hx : ∀ᶠ n in atTop, HS (X n) ∧ hsNorm (X n) ≤ M) (hl : HS L)
    (h : Strong (fun n => adjoint (X n)) (adjoint L)) (hb : HS B)
    (hy : ∀ᶠ n in atTop, HS (Y n)) (ht : Tendsto (fun n => hsNorm (Y n - B)) atTop (𝓝 0)) :
    Tendsto (fun n => form (X n) (Y n)) atTop (𝓝 (form L B)) := by
  have ht' := (ht.const_mul M).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (form_limit_of_adjoint hx hl h hb))
  rw [mul_zero,zero_add] at ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [hx,hy] with n hn hm
  refine (triangle _ (form (X n) B) _).trans (add_le_add ?_ le_rfl)
  rw [← hn.1.subR hm hb]
  exact (hn.1.schwarz (hm.closedSub hb)).trans (mul_le_mul_of_nonneg_right hn.2
    (Real.sqrt_nonneg _))

variable {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}
  (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
  (hb : Tendsto b atTop (𝓝 b₀))
  (hr : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))

include ht hd hp hb hr

/-- Weak convergence in the Hilbert–Schmidt ideal with the difference
generator specified against all harmonics in the frame of e. -/
theorem scaledDifference_weak_limit (e : Point) :
    ∃ L : Op, HS L ∧
      (∀ i, adjoint L (axialMode e i) = -(adjoint (rotor b₀ t) (differenceGenerator e i))) ∧
      ∀ B : Op, HS B → Tendsto
        (fun n => diagonalTrace (scaledDifference (δ n) e * pair (δ n) (b n) ^ r n * B))
        atTop (𝓝 (diagonalTrace (L * B))) := by
  obtain ⟨L,hL,h,hgen⟩ := scaledDifference_adjoint_limit ht hd hp hb hr e
  obtain ⟨M,_,hM⟩ := scaledDifference_eventually ht hd hp hb hr e (A := fun _ => 1)
    (hp.mono fun _ hn => energy_id hn)
  simp only [one_mul] at hM
  exact ⟨L,hL,hgen,fun _ hB => form_limit_of_adjoint hM hL h hB⟩

/-- One scaled edge difference on the first arc, paired with an ordinary
second arc. Both fields and the relative arc times can vary. -/
theorem difference_trace_limit {c : ℕ → ℝ} {s : ℕ → ℕ} {u c₀ : ℝ} (hu : 0 < u)
    (hc : Tendsto c atTop (𝓝 c₀))
    (hs : Tendsto (fun n => 2 * ((s n : ℝ) * (δ n)^2)) atTop (𝓝 u)) (e : Point) :
    ∃ L : Op, HS L ∧
      (∀ i, adjoint L (axialMode e i) = -(adjoint (rotor b₀ t) (differenceGenerator e i))) ∧
      Tendsto (fun n => diagonalTrace (scaledDifference (δ n) e * pair (δ n) (b n) ^ r n *
        pair (δ n) (c n) ^ s n)) atTop (𝓝 (diagonalTrace (L * rotor c₀ u))) := by
  obtain ⟨L,hL,h,hgen⟩ := scaledDifference_adjoint_limit ht hd hp hb hr e
  obtain ⟨M,_,hM⟩ := scaledDifference_eventually ht hd hp hb hr e (A := fun _ => 1)
    (hp.mono fun _ hn => energy_id hn)
  simp only [one_mul] at hM
  exact ⟨L,hL,hgen,form_limit_of_adjoint_vary hM hL h (rotor_hs c₀ hu).1
    ((block_hs hu hd hp hc hs).mono fun _ hn => hn.1) (block_limit hu hd hp hc hs)⟩

end Pendulum.Spherical
