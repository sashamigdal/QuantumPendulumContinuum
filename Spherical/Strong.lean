module

public import Spherical.Phase

/-!
# Passing from fixed spherical harmonics to the full Hilbert space

Strong convergence and an eventual bound on the operator norms are stable
under products. For the commutators it is enough to check the limit on
individual basis vectors.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology NormedSpace

structure Strong (A : ℕ → Op) (B : Op) : Prop where
  bound : ∃ C : ℝ, ∀ᶠ n in atTop, ‖A n‖ ≤ C
  point : ∀ v : Modes, Tendsto (fun n => A n v) atTop (𝓝 (B v))

namespace Strong
variable {A D : ℕ → Op} {B E : Op}

theorem of_basis {C : ℝ} (_hc : 0 ≤ C) (hC : ∀ᶠ n in atTop, ‖A n‖ ≤ C)
    (h : ∀ i, Tendsto (fun n => A n (basis i)) atTop (𝓝 (B (basis i)))) :
    Strong A B := by
  refine ⟨⟨C, hC⟩, fun v => ?_⟩
  have hs : HasSum (fun i => v i • basis i) v := by
    refine (lp.hasSum_single (by simp) v).congr_fun ?_
    intro i
    rw [basis, ← lp.single_smul, smul_eq_mul, mul_one]
  have finite (s : Finset ℕ) : Tendsto (fun n => A n (∑ i ∈ s, v i • basis i))
      atTop (𝓝 (B (∑ i ∈ s, v i • basis i))) := by
    simp only [map_sum, map_smul]
    exact tendsto_finsetSum _ fun i _ => (h i).const_smul (v i)
  rw [Metric.tendsto_nhds]
  intro ε he
  have hs' : Tendsto (fun s : Finset ℕ => (C + ‖B‖) * ‖v - ∑ i ∈ s, v i • basis i‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub hs).norm.const_mul (C + ‖B‖)
  obtain ⟨s, hs₁⟩ := (hs'.eventually_lt_const (half_pos he)).exists
  let w := ∑ i ∈ s, v i • basis i
  filter_upwards [hC, (Metric.tendsto_nhds.mp (finite s)) _ (half_pos he)] with n hn hn'
  rw [dist_eq_norm] at hn' ⊢
  have h₁ := (A n).le_of_opNorm_le hn (v-w)
  have h₂ := B.le_opNorm (v-w)
  rw [map_sub] at h₁ h₂
  have h₃ := triangle (A n v) (A n w) (B v)
  have h₄ := triangle (A n w) (B w) (B v)
  rw [norm_sub_rev (B w)] at h₄
  change (C + ‖B‖) * ‖v - w‖ < ε/2 at hs₁
  change ‖A n w - B w‖ < ε/2 at hn'
  linarith only [h₁, h₂, h₃, h₄, hs₁, hn']

theorem vary (h : Strong A B) {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => A n (x n)) atTop (𝓝 (B v)) := by
  obtain ⟨C,hC⟩ := h.bound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := ((tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul C).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (h.point v))
  rw [mul_zero, zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hC] with n hn
  refine (triangle _ (A n v) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (A n).le_of_opNorm_le hn _

theorem mul (ha : Strong A B) (hd : Strong D E) :
    Strong (fun n => A n * D n) (B*E) := by
  refine ⟨?_, fun x => ha.vary (hd.point x)⟩
  obtain ⟨C,hC⟩ := ha.bound
  obtain ⟨F,hF⟩ := hd.bound
  refine ⟨C*F, ?_⟩
  filter_upwards [hC,hF] with n hc hf
  exact (norm_mul_le _ _).trans (mul_le_mul hc hf (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem of_norm (h : Tendsto A atTop (𝓝 B)) : Strong A B :=
  ⟨⟨‖B‖ + 1, h.norm.eventually_le_const (by linarith)⟩,
    fun x => (show Continuous (fun T : Op => T x) from continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp h⟩

theorem smul (h : Strong A B) {a : ℕ → ℂ} {b : ℂ} (ha : Tendsto a atTop (𝓝 b)) :
    Strong (fun n => a n • A n) (b • B) := by
  refine ⟨?_, fun x => ha.smul (h.point x)⟩
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨(‖b‖+1)*C, ?_⟩
  filter_upwards [hC,ha.norm.eventually_le_const (show ‖b‖ < ‖b‖+1 by linarith)] with n hc hf
  rw [norm_smul]
  exact mul_le_mul hf hc (norm_nonneg _) (by positivity)

local instance : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op

theorem rotated (h : Strong A B) {Y : ℕ → Op} {Z : Op}
    (hy : Tendsto Y atTop (𝓝 Z)) (s : ℝ) :
    Strong (fun n => rotate (Y n) (A n) s) (rotate Z B s) :=
  ((of_norm (exp_continuous.continuousAt.tendsto.comp (hy.const_smul s))).mul h).mul
    (of_norm (exp_continuous.continuousAt.tendsto.comp (hy.neg.const_smul s)))

end Strong
end Pendulum.Spherical
