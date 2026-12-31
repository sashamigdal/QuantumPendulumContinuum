module

public import Spherical

/-!
# Power densities on the full interval of turning angles

Take N = 2(n+3) and the probability density proportional to (π−β)^q.
The examples q = 0, 1, 2, 4 of Supplement S38 all have q < 5.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.CorrelationExample
open Filter Topology MeasureTheory Set

def length (n : ℕ) := 2 * (n+3)
def coefficient (q : ℕ) : ℝ := (q+1 : ℝ) / Real.pi^(q+1)
def density (q : ℕ) (β : ℝ) := coefficient q * (Real.pi - β)^q

theorem probability (q : ℕ) :
    (∀ β ∈ Ioo (0:ℝ) Real.pi, 0 ≤ density q β) ∧
    (∫ β in Ioo (0:ℝ) Real.pi, density q β) = 1 := by
  constructor
  · intro β hβ
    exact mul_nonneg (by unfold coefficient; positivity) (pow_nonneg (sub_nonneg.mpr hβ.2.le) _)
  · unfold density coefficient
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^q),
      sub_self, sub_zero, integral_pow, zero_pow (by omega : q+1 ≠ 0), sub_zero]
    field_simp

theorem correlation (q : ℕ) (hq : q < 5) {h : ℝ} (hh : h ≠ 0) (e : Point) :
    (∀ᶠ n in atTop, correlationDenominator (length n) 0 h (density q) e ≠ 0) ∧
    Tendsto (fun n => (length n : ℂ) * finiteCorrelation (length n) 0 h (density q) e)
      atTop (𝓝 (rotorCorrelation q h)) := by
  have hN : Tendsto length atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ length n by unfold length; omega) tendsto_id
  have he : ∀ᶠ n in atTop, Even (length n) :=
    .of_forall fun n => ⟨n+3, by unfold length; omega⟩
  have ha : 0 < coefficient q := by unfold coefficient; positivity
  have hc : Continuous (density q) := by unfold density; fun_prop
  refine conditional_correlation_limit hN he le_rfl Real.pi_pos ha (by linarith) hh
    hc.measurable (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_ ?_ e
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hp : 0 < δ := hδ
    rw [density, sub_sub_cancel, Real.rpow_natCast, div_self (by positivity)]
  · intro _
    refine ⟨0, |density q 0|+1, by norm_num, ?_, by positivity, ?_⟩
    · have : (q : ℝ) < 5 := by exact_mod_cast hq
      linarith
    · have ht := (hc.abs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [ht.eventually_le_const (show |density q 0| < |density q 0|+1 by linarith)]
        with β hb
      simpa using hb

end Pendulum.Spherical.CorrelationExample
