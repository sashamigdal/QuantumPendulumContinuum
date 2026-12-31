module

public import Spherical.SpinDrift
public import Spherical.ShiftedLoss
public import Spherical.IncrementTrace

/-!
# Dissipation on a block of consecutive steps

In a block of twice m steps choose two instants m steps apart
where the sum of the losses is at most the total loss divided by m.
Propagate the rotating comparison between those instants. The
accumulated phase can be large, but the square of its variation across
one step is of order 1/m in the range considered here.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap Finset PhaseJump

theorem physical_loss {β : ℝ} (hd : 0 < β) (hu : β ≤ Real.pi/4) (b : ℝ) (v : Modes) :
    stepLoss β v^2 = ‖v‖^2 - ‖physicalStep β b v‖^2 := by
  rw [physicalStep,fullStep_eq_step _ ⟨hd,hu⟩,mul_apply_eq_comp,phase_isometric,stepLoss_sq]

private theorem select_pair (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ) :
    ∃ j : ℕ, j < m ∧ (m:ℝ) * ((f j - f (j+1)) + (f (j+m) - f (j+m+1))) ≤
      f 0 - f (2*m) := by
  let g (j : ℕ) := (f j - f (j+1)) + (f (j+m) - f (j+m+1))
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range m) g (nonempty_range_iff.mpr hm.ne')
  refine ⟨j,mem_range.mp hj,?_⟩
  have h : ∑ _ ∈ range m, g j ≤ ∑ k ∈ range m, g k := sum_le_sum fun k hk => hmin k hk
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  unfold g
  rw [sum_add_distrib,sum_range_sub']
  simp_rw [show ∀ j, j+m+1 = j+1+m by intro j; omega]
  rw [sum_range_sub' (fun i => f (i+m)),zero_add,two_mul]
  ring

private theorem phase_scale {A B L β θ b : ℝ} {m : ℕ} (hd : 0 < β)
    (hL : 0 < L) (hb : β*|b| ≤ A) (hm : β*m^2 ≤ B)
    (ht : θ^2 ≤ L*β^2*m) {j : ℕ} (hj : j ≤ m) :
    (β*(|(j:ℝ)*b| * |θ|))^2 * m ≤ (A*B)^2*L := by
  have hA : 0 ≤ A := (by positivity : 0 ≤ β*|b|).trans hb
  rw [abs_mul,Nat.abs_cast]
  calc
    _ = (β*|b|)^2 * (j:ℝ)^2 * θ^2 * m := by rw [← sq_abs θ]; ring
    _ ≤ A^2 * (m:ℝ)^2 * (L*β^2*m) * m := by gcongr
    _ = (A * (β*m^2))^2*L := by ring
    _ ≤ _ := by gcongr

private theorem drift_cost {X Y U n Q : ℝ} (hQ : 0 < Q) (hn : 0 < n)
    (hx : X^2*n ≤ Q*U^2) :
    10000*(Y^2+X*Y) ≤ (10000+10^14*Q)*Y^2 + U^2/(10^6*n) := by
  have hy : X*Y ≤ Y^2*(10^10*Q) + X^2/(10^10*Q) := by
    field_simp
    nlinarith only [sq_nonneg (10^10*Q*Y-X),sq_nonneg X,sq_nonneg (10^10*Q*Y)]
  have h : 10000*(X^2/(10^10*Q)) ≤ U^2/(10^6*n) := by
    field_simp
    linarith
  linarith only [h,hy]

private theorem drift_block {A B L β θ b : ℝ} {m : ℕ} (hd : 0 < β) (hu : β ≤ Real.pi/4)
    (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) (hb : β*|b| ≤ A) (hm : β*m^2 ≤ B)
    (ht : θ^2 ≤ L*β^2*m) (hn : 0 < m) (g : Frame) (v : Modes) :
    let S := physicalStep β b
    spinDrift g θ (m*b) ((S^m) v) ≤ spinDrift g θ 0 v +
      (10000+10^14*((A*B)^2*L)) * (‖v‖^2-‖(S^m) v‖^2) + ‖v‖^2/10^6 := by
  intro S
  let w := fun j : ℕ => (S^j) v
  let Q := (A*B)^2*L
  let K := 10000+10^14*Q
  have hn' : (0:ℝ) < m := by positivity
  have aux (j : ℕ) (hj : j ≤ m) :
      spinDrift g θ (j*b) (w j) ≤ spinDrift g θ 0 v +
        K*(‖v‖^2-‖w j‖^2) + (j:ℝ)*(‖v‖^2/(10^6*m)) := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      have hj' : j ≤ m := by omega
      have hx : (β*(|(j:ℝ)*b| * |θ|)*‖w j‖)^2 * m ≤ Q*‖v‖^2 := by
        have hw : ‖w j‖ ≤ ‖v‖ := contraction (physicalPower_unit _ _ _) _
        rw [mul_pow,mul_right_comm]
        exact mul_le_mul (phase_scale hd hL hb hm ht hj')
          (pow_le_pow_left₀ (norm_nonneg _) hw _) (sq_nonneg _) (by unfold Q; positivity)
      have hc := drift_cost (Y := stepLoss β (w j)) (by unfold Q; positivity) hn' hx
      have hw : w (j+1) = S (w j) := by unfold w; rw [pow_succ',mul_apply_eq_comp]
      have he : spinDrift g θ (↑(j+1:ℕ)*b) (w (j+1)) =
          spinDrift g θ (j*b) (step β (w j)) := by
        rw [hw,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        unfold S physicalStep
        rw [mul_apply_eq_comp,fullStep_eq_step _ ⟨hd,hu⟩,spinDrift_next]
      have hl : spinDrift g θ (j*b) (step β (w j)) ≤ spinDrift g θ (j*b) (w j) +
          10000*(stepLoss β (w j)^2 + β*(|(j:ℝ)*b| * |θ|)*‖w j‖*stepLoss β (w j)) :=
        shifted_loss hd hu g θ (j*b) (w j)
      have ht' : stepLoss β (w j)^2 = ‖w j‖^2-‖w (j+1)‖^2 := by
        rw [hw]; exact physical_loss hd hu b _
      rw [he,Nat.cast_succ]
      rw [ht'] at hl hc
      unfold K
      have ih' := ih hj'
      unfold K at ih'
      linarith only [hl,hc,ih']
  have h := aux m le_rfl
  rw [show (m:ℝ)*(‖v‖^2/(10^6*m)) = ‖v‖^2/10^6 by field_simp] at h
  exact h

theorem physical_decreasing (β b : ℝ) (v : Modes) {i j : ℕ} (hij : i ≤ j) :
    ‖(physicalStep β b ^ j) v‖^2 ≤ ‖(physicalStep β b ^ i) v‖^2 := by
  rw [← Nat.sub_add_cancel hij,pow_add,mul_apply_eq_comp]
  exact pow_le_pow_left₀ (norm_nonneg _) (contraction (physicalPower_unit _ _ _) _) _

/-- A phase detection inequality on one block bounds the norm seen by
a test operator P at some time in the second half. The two uses are
P = 1 and a cutoff outside the two polar caps. -/
theorem block_detection {A B L : ℝ} (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {β b : ℝ} {m : ℕ} {P : Op},
      0 < β → β ≤ Real.pi/4 → β*|b| ≤ A → β*m^2 ≤ B → 0 < m →
      (∀ v : Modes, ∃ (g : Frame) (θ : ℝ), θ^2 ≤ L*β^2*m ∧
        (1/10000:ℝ)*‖P v‖^2 ≤ 2*spinDrift g θ (m*b) v + 2*spinDrift g θ 0 v) →
      ∀ v : Modes, ∃ j : ℕ, j < m ∧
        ‖P ((physicalStep β b ^ (j+m)) v)‖^2 ≤ ‖v‖^2/16 +
          K * (‖v‖^2 - ‖(physicalStep β b ^ (2*m)) v‖^2) := by
  let U := 10000+10^14*((A*B)^2*L)
  let V := 1024*(1+L)
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨20000*(U+V),by positivity,?_⟩
  intro β b m P hd hu hb hm hn htest v
  let S := physicalStep β b
  let w := fun j : ℕ => (S^j) v
  let E := ‖v‖^2 - ‖w (2*m)‖^2
  have hw (j : ℕ) : ‖w j‖^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (contraction (physicalPower_unit _ _ _) _) _
  have hdif (j : ℕ) : ‖w j‖^2 - ‖w (j+1)‖^2 = stepLoss β (w j)^2 := by
    rw [physical_loss hd hu b,show w (j+1) = physicalStep β b (w j) by
      unfold w; rw [pow_succ',mul_apply_eq_comp]]
  obtain ⟨j,hj,hs⟩ := select_pair m hn (fun i => ‖w i‖^2)
  refine ⟨j,hj,?_⟩
  rw [hdif,hdif,show w 0 = v by simp [w]] at hs
  obtain ⟨g,θ,hθ,ht⟩ := htest (w (j+m))
  have hmn : (1:ℝ) ≤ m := by exact_mod_cast hn
  have hc : 1024*(1+θ^2/β^2) ≤ V*m := by
    have h₁ : θ^2/β^2 ≤ L*m := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold V
    linarith
  have bound (i : ℕ) : spinDrift g θ 0 (w i) ≤ V*m*stepLoss β (w i)^2 := by
    rw [spinDrift_zero]
    exact (spin_rotation_loss hd hu _ _ _).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hh : spinDrift g θ 0 (w j) + spinDrift g θ 0 (w (j+m)) ≤ V*E := by
    refine (add_le_add (bound j) (bound (j+m))).trans ?_
    rw [← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hV.le
  have hprop := drift_block hd hu hA hB hL hb hm hθ hn g (w j)
  dsimp only at hprop
  have heq : (physicalStep β b ^ m) (w j) = w (j+m) := by
    unfold w S
    rw [add_comm j,pow_add,mul_apply_eq_comp]
  rw [heq] at hprop
  have h₁ : ‖w j‖^2-‖w (j+m)‖^2 ≤ E := sub_le_sub (hw _)
    (physical_decreasing β b v (by omega))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hU.le
  change spinDrift g θ (m*b) (w (j+m)) ≤ spinDrift g θ 0 (w j) +
    U * (‖w j‖^2-‖w (j+m)‖^2) + ‖w j‖^2/10^6 at hprop
  change ‖P (w (j+m))‖^2 ≤ ‖v‖^2/16 + 20000*(U+V)*E
  linarith only [ht,hprop,h₂,hh,hw j,sq_nonneg ‖v‖]

end Pendulum.Spherical
