module

public import Spherical.DysonDiscrete
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Approximation on the discrete time grid

We let the input vector and the number of steps vary with the mesh.
The factorial bound makes it possible to pass from any fixed order of
the Dyson expansion to the whole product.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Finset Filter Topology

/-- A uniform operator bound lets a strong limit act on converging inputs. -/
theorem moving_input {F : ℕ → Op} {V : Op} {C : ℝ} (hf : ∀ᶠ n in atTop, ‖F n‖ ≤ C)
    (hv : ∀ x : Modes, Tendsto (fun n => F n x) atTop (𝓝 (V x)))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => F n (x n)) atTop (𝓝 (V v)) := by
  have h : Tendsto (fun n => F n (x n) - F n v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul C
    rw [mul_zero] at h₁
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
    filter_upwards [hf] with n hn
    rw [← map_sub]
    exact ((F n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa only [zero_add, sub_add_cancel] using h.add (hv v)

/-- The last r − 1 − i intervals occupy time t − u in the limit. -/
theorem clock_rest {h : ℕ → ℝ} {r i : ℕ → ℕ} {t u : ℝ}
    (hh : Tendsto h atTop (𝓝 0))
    (hr : Tendsto (fun n => (r n : ℝ) * h n) atTop (𝓝 t))
    (hi : Tendsto (fun n => (i n : ℝ) * h n) atTop (𝓝 u))
    (hir : ∀ᶠ n in atTop, i n < r n) :
    Tendsto (fun n => ((r n - 1 - i n : ℕ) : ℝ) * h n) atTop (𝓝 (t-u)) := by
  have hlim := (hr.sub hh).sub hi
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hir] with n hn
  rw [Nat.cast_sub (by omega : i n ≤ r n - 1), Nat.cast_sub (by omega : 1 ≤ r n),
    Nat.cast_one]
  ring

/-- Each summand in the discrete recursion has a bound independent of
the mesh and of its position in the sum. -/
theorem discrete_grid_bound {P R D : ℕ → Op} {h : ℕ → ℝ} {C : ℝ}
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hR : ∀ n, ‖R n‖ ≤ 1)
    (he : ∀ᶠ n in atTop, P n = R n + h n • D n)
    (hh : ∀ᶠ n in atTop, 0 ≤ h n) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    {t : ℝ} {r : ℕ → ℕ} (ht : 0 ≤ t) (hr : Tendsto (fun n => (r n : ℝ) * h n) atTop (𝓝 t))
    {x : ℕ → Modes} {v : Modes} (hx : Tendsto x atTop (𝓝 v)) (m : ℕ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i : ℕ, i < r n →
      ‖discrete (R n) (D n) (h n) m (r n - 1 - i) (D n ((R n ^ i) (x n)))‖ ≤ B := by
  refine ⟨(1 + ((t+1)*C)^m / m.factorial) * (C * (‖v‖+1)), ?_⟩
  filter_upwards [hP, he, hh, hD, hr.eventually_le_const (by linarith : t < t+1),
    hx.norm.eventually_le_const (by linarith : ‖v‖ < ‖v‖+1)] with n hp he' hh' hd hc hn
  intro i _
  have hC := (norm_nonneg _).trans hd
  have hc' : ((r n - 1 - i : ℕ) : ℝ) * h n ≤ t + 1 :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh') hc
  refine (discrete_bound hp (hR n) he' hh' hd m _ _ hc').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((D n).le_opNorm _).trans
    (mul_le_mul hd ((contraction (power_bound (hR n) i) _).trans hn) (norm_nonneg _) hC)

/-- A complete-space version of the two-limit argument. The approximation
bound can begin at a different mesh index for each fixed order. -/
theorem approximation_limit {u v : ℕ → Modes} {w : ℕ → ℕ → Modes} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hw : ∀ m, Tendsto (w m) atTop (𝓝 (v m)))
    (hu : ∀ m, ∀ᶠ n in atTop, dist (u n) (w m n) ≤ a m) :
    ∃ y : Modes, Tendsto u atTop (𝓝 y) ∧ Tendsto v atTop (𝓝 y) := by
  have hcu : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := (ha.eventually_lt_const (show 0 < ε/3 by positivity)).exists
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hw m).cauchySeq (ε/3) (by positivity)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hu m)
    refine ⟨max N M, fun i hi j hj => ?_⟩
    obtain ⟨hi₁,hi₂⟩ := max_le_iff.mp hi
    obtain ⟨hj₁,hj₂⟩ := max_le_iff.mp hj
    apply (dist_triangle4 (u i) (w m i) (w m j) (u j)).trans_lt
    rw [dist_comm (w m j) (u j)]
    linarith only [hM i hi₂, hM j hj₂, hN i hi₁ j hj₁, hm]
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨y, hy, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ha
  apply Eventually.of_forall
  intro m
  rw [dist_comm]
  exact le_of_tendsto (hy.dist (hw m)) (hu m)

end Pendulum.Spherical
