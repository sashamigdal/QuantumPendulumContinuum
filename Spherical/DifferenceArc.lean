module

public import Spherical.DifferenceEnergy

/-!
# A scaled edge difference followed by a long arc

An intervening product can contain any fixed number of free steps
and smooth contractive multipliers. Its effect is recorded in the
energy bound for the product. One half of the arc controls the
energy and the other supplies the Hilbert–Schmidt estimate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap

/-- Contractions whose energy loss is controlled on the scale δ. -/
structure EnergyBound (δ D : ℝ) (A : Op) : Prop where
  nonneg : 0 ≤ D
  unit : ‖A‖ ≤ 1
  loss : ∀ v, stepLoss δ (A v) ≤ D * (stepLoss δ v + δ * ‖v‖)

variable {δ : ℝ}

theorem energy_id (hd : 0 < δ) : EnergyBound δ 1 1 where
  nonneg := zero_le_one
  unit := norm_one.le
  loss v := by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)

theorem energy_step (hd : 0 < δ) (hu : δ ≤ Real.pi/4) : EnergyBound δ 1 (step δ) where
  nonneg := zero_le_one
  unit := step_norm _
  loss v := by
    rw [one_mul]
    exact (stepLoss_step hd hu v).trans (le_add_of_nonneg_right (by positivity))

theorem EnergyBound.mul {D E : ℝ} {A B : Op} (ha : EnergyBound δ D A)
    (hb : EnergyBound δ E B) (hd : 0 < δ) : EnergyBound δ (D*(E+1)) (A*B) where
  nonneg := mul_nonneg ha.nonneg (add_nonneg hb.nonneg zero_le_one)
  unit := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha.unit).trans hb.unit)
  loss v := by
    rw [mul_apply_eq_comp,mul_assoc D]
    refine (ha.loss _).trans (mul_le_mul_of_nonneg_left ?_ ha.nonneg)
    rw [add_mul, one_mul]
    exact add_le_add (hb.loss _) ((mul_le_mul_of_nonneg_left
      (contraction hb.unit _) hd.le).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

/-- The increment divided by δ². -/
def scaledDifference (δ : ℝ) (e : Point) : Op := (δ^2)⁻¹ • difference δ e

theorem scaledDifference_bound {D L : ℝ} {A P : Op} (hd : 0 < δ)
    (hu : δ ≤ Real.pi/4) (e : Point) (ha : EnergyBound δ D A) (hp : ‖P‖ ≤ 1)
    (hl : ‖lossOp δ * P‖ ≤ δ * L) :
    ‖scaledDifference δ e * (A*P)‖ ≤ D * (L+1) + 1/2 := by
  have hL := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hl) hd
  have hD := ha.nonneg
  apply opNorm_le_bound _ (by positivity)
  intro v
  have h₁ : stepLoss δ (P v) ≤ δ * L * ‖v‖ := by
    rw [← lossOp_norm_apply hd hu]
    exact (lossOp δ * P).le_of_opNorm_le hl _
  have h₂ := (ha.loss (P v)).trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left (contraction hp v) hd.le)) hD)
  have h₃ := (contraction ha.unit _).trans (contraction hp v)
  have hcos : 1 - Real.cos δ ≤ δ^2/2 :=
    by linarith only [Real.one_sub_sq_div_two_le_cos (x := δ)]
  rw [scaledDifference, mul_apply_eq_comp,mul_apply_eq_comp, smul_apply,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (difference_bound hd hu _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂ hd.le)
    (mul_le_mul hcos h₃ (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- Smooth factors between the edge and the arc can vary with the
mesh. Both the field bound and the scaled times are uniform. -/
theorem scaledDifference_insert_hs {a : ℝ} (ha : 0 < a) (t B D : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ b : ℝ} {k : ℕ} {A : Op}, 0 < δ → δ ≤ Real.pi/4 →
      |b| ≤ B → 4 ≤ k → a ≤ k * δ^2 → k * δ^2 ≤ t → EnergyBound δ D A →
      ∀ e : Point, HS (scaledDifference δ e * (A * pair δ b ^ k)) ∧
        hsNorm (scaledDifference δ e * (A * pair δ b ^ k)) ≤ M := by
  obtain ⟨C,hC,hc⟩ := pair_comparison_uniform B
  have hg := gap_pos
  let L := 1 / Real.sqrt (a/3) + 2*C*Real.sqrt t
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨(|D| *(L+1)+1/2) * Real.sqrt (2 + 84 / (a*gap)),by positivity,?_⟩
  intro δ b k A hd hu hb hk hr ht hA e
  obtain ⟨j,m,rfl,hj,hj',hm,hm'⟩ := split_clock hk hr ht
  obtain ⟨hp,hp'⟩ := pair_arc_smoothing (b := b) hd hu hj ha hj'
  have h := lossOp_arc hd hu hC (by positivity) hm hm' (hc _ _ hd hu hb)
  have h' := scaledDifference_bound hd hu e hA (power_bound (pair_norm _ _) _) h
  rw [pow_add, ← mul_assoc A, ← mul_assoc]
  refine ⟨hp.left _,(hp.leftBound _).trans (mul_le_mul ?_ hp' (Real.sqrt_nonneg _)
    (by positivity))⟩
  exact h'.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) le_rfl)

/-- In particular, a single scaled difference followed immediately by
the long arc is uniformly bounded in Hilbert–Schmidt norm. -/
theorem scaledDifference_hs {a : ℝ} (ha : 0 < a) (t B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ b : ℝ} {k : ℕ}, 0 < δ → δ ≤ Real.pi/4 →
      |b| ≤ B → 4 ≤ k → a ≤ k * δ^2 → k * δ^2 ≤ t →
      ∀ e : Point, HS (scaledDifference δ e * pair δ b ^ k) ∧
        hsNorm (scaledDifference δ e * pair δ b ^ k) ≤ M := by
  obtain ⟨M,hM,h⟩ := scaledDifference_insert_hs ha t B 1
  refine ⟨M,hM,fun {δ b k} hd hu hb hk hr ht e => ?_⟩
  simpa only [one_mul] using h hd hu hb hk hr ht (energy_id hd) e

end Pendulum.Spherical
