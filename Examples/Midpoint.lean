module

public import Spherical

/-!
# Opposite marks on even walks

The separation n+1 alternates between odd and even. The two limiting fields
are h and −h, so the two heat factors yield the time-one rotor. The example
covers the geometric return integral and the harmonic trace for every real source.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Midpoint
open Filter Topology

def length (n : ℕ) := 2 * (n+1)
def separation (n : ℕ) := n+1
def angle (n : ℕ) := 1 / Real.sqrt (length n)

theorem time_one (h : ℝ) :
    heatTrace calculus rotor (1/2) 1 h =
      ∑' i, inner ℂ (basis i) (rotor h 1 (basis i)) := by
  have he : rotor (-h) = rotor h := by
    unfold rotor
    rw [show potential (-h) = potential h by simp [potential]]
  have ht : 0 ≤ (1:ℝ)/2 := by norm_num
  have hk := rotor_add h ht ht
  norm_num at hk
  rw [heatTrace, show (1:ℝ) - 1/2 = 1/2 by norm_num]
  rw [one_pow, one_mul, show (2:ℝ) * (1/2) = 1 by norm_num, div_one, div_one, he]
  simp_rw [hk]
  rfl

private theorem data :
    Tendsto length atTop atTop ∧ (∀ᶠ n in atTop, Even (length n)) ∧
    Tendsto (fun n => (separation n : ℝ) / length n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => Real.sqrt (length n) * angle n) atTop (𝓝 1) := by
  have hN : Tendsto length atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    unfold length
    omega
  have he : ∀ᶠ n in atTop, Even (length n) :=
    Eventually.of_forall fun n => ⟨n+1, two_mul (n+1)⟩
  have hm : Tendsto (fun n => (separation n : ℝ) / length n) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [separation, length, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    have hp : (0 : ℝ) < n + 1 := by positivity
    field_simp
  have hs : Tendsto (fun n => Real.sqrt (length n) * angle n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hp : (0 : ℝ) < length n := by unfold length; positivity
    exact (mul_one_div _ _ |>.trans (div_self (Real.sqrt_pos_of_pos hp).ne')).symm
  exact ⟨hN,he,hm,hs⟩

theorem limit (h : ℝ) :
    Tendsto (fun n =>
      sphericalTrace length separation angle (fun _ => h) n /
        freeTrace calculus length separation (fun i => step (angle i)) n)
      atTop (𝓝 ((∑' i, inner ℂ (basis i) (rotor h 1 (basis i))) /
        ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat 1 l : ℝ) : ℂ))) := by
  obtain ⟨hN,he,hm,hs⟩ := data
  have hl : ∀ᶠ n in atTop, separation n ≤ length n :=
    Eventually.of_forall fun n => by unfold length separation; omega
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hy : (1:ℝ)/2 < 1 := by norm_num
  have hh := (continuum_limit hN he hl hx hy zero_lt_one hm hs
    (tendsto_const_nhds (x := h))).2.2.2
  rwa [time_one h, (normalization hx hy zero_lt_one).1, one_pow] at hh

/-- The same ratio with heat-regularized return on the actual unit sphere. -/
theorem geometric (h : ℝ) :
    Tendsto (fun n =>
      midpointWalk (length n) (separation n) (Real.pi - angle n) h /
        midpointWalk (length n) (separation n) (Real.pi - angle n) 0)
      atTop (𝓝 ((∑' i, inner ℂ (basis i) (rotor h 1 (basis i))) /
        ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat 1 l : ℝ) : ℂ))) := by
  obtain ⟨hN,he,hm,hs⟩ := data
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hy : (1:ℝ)/2 < 1 := by norm_num
  have hh := (geometric_limit hN he hx hy zero_lt_one hm hs
    (tendsto_const_nhds (x := h))).2.2.2
  rwa [time_one h, (normalization hx hy zero_lt_one).1, one_pow] at hh

end Pendulum.Spherical.Midpoint
