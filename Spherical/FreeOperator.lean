module

public import Spherical.FreeLimit
public import Spherical.Step
public import Spherical.Ideal

/-!
# The zero-field heat operator on the harmonic Hilbert space

Degrees are indexed by the integer square root of the basis index.
Summing over the successive square intervals identifies the spectral
series with the column norm and the trace pairing.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset ContinuousLinearMap
open scoped InnerProductSpace

/-- Heat evolution for nonnegative time. The value at negative time is a
total extension and does not occur in the estimates. -/
def heatOp (t : ℝ) : Op :=
  if ht : 0 ≤ t then
    diag (freeHeat t) (fun l => by rw [abs_of_pos (freeHeat_pos t l)]; exact freeHeat_le_one ht l)
  else 1

theorem heatOp_apply {t : ℝ} (ht : 0 ≤ t) (v : Modes) (i : ℕ) :
    heatOp t v i = (freeHeat t i.sqrt : ℂ) * v i := by
  rw [heatOp, dite_eq_left ht, diag_apply]

theorem heatOp_basis {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    heatOp t (basis i) = (freeHeat t i.sqrt : ℂ) • basis i := by
  apply lp.ext
  funext j
  change heatOp t (basis i) j = (freeHeat t i.sqrt : ℂ) * basis i j
  rw [heatOp_apply ht]
  by_cases h : j = i
  · rw [h]
  · simp [basis, lp.single_apply_ne _ _ _ h]

theorem step_pow_basis {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) (k i : ℕ) :
    (step δ ^ k) (basis i) = ((p i.sqrt δ ^ k : ℝ) : ℂ) • basis i := by
  apply lp.ext
  funext j
  change (step δ ^ k) (basis i) j = ((p i.sqrt δ ^ k : ℝ) : ℂ) * basis i j
  rw [step_pow_apply _ hδ hd]
  by_cases h : j = i
  · rw [h]
  · simp [basis, lp.single_apply_ne _ _ _ h]

theorem heatOp_initial (i : ℕ) : heatOp 0 (basis i) = basis i := by
  simp [heatOp_basis le_rfl, freeHeat]

theorem heatOp_continuous {t : ℝ} (ht : 0 < t) (i : ℕ) :
    ContinuousAt (fun s => heatOp s (basis i)) t := by
  have h : Continuous (fun s => (freeHeat s i.sqrt : ℂ) • basis i) := by
    unfold freeHeat
    fun_prop
  apply h.continuousAt.congr
  filter_upwards [le_mem_nhds ht] with s hs
  exact (heatOp_basis hs i).symm

private theorem sum_degrees (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n^2), f i.sqrt = ∑ l ∈ range n, (2 * (l : ℝ) + 1) * f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring, sum_range_add, ih, sum_range_succ _ n]
    congr 1
    calc
      _ = ∑ _i ∈ range (2*n+1), f n := by
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        congr 1
        apply le_antisymm
        · apply Nat.lt_succ_iff.mp
          rw [Nat.sqrt_lt]
          nlinarith
        · rw [Nat.le_sqrt]
          nlinarith
      _ = _ := by simp

/-- A nonnegative spectral sum with the multiplicity 2l+1 is exactly the
sum over all columns. -/
theorem hasSum_degrees {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hs : Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * f l)) :
    HasSum (fun i : ℕ => f i.sqrt) (∑' l : ℕ, (2 * (l : ℝ) + 1) * f l) := by
  have h' : Summable (fun i : ℕ => f i.sqrt) := by
    apply summable_of_sum_range_le (fun _ => hf _) (c := ∑' l : ℕ, (2 * (l : ℝ) + 1) * f l)
    intro n
    have hle : range n ⊆ range (n^2) := range_mono (Nat.le_self_pow (by decide) n)
    refine (sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => hf _)).trans ?_
    rw [sum_degrees]
    exact hs.sum_le_tsum _ (fun _ _ => mul_nonneg (by positivity) (hf _))
  have h := h'.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  simp only [Function.comp_def, sum_degrees] at h
  rw [← tendsto_nhds_unique h hs.hasSum.tendsto_sum_nat]
  exact h'.hasSum

theorem freeHeat_add (s t : ℝ) (l : ℕ) :
    freeHeat (s+t) l = freeHeat s l * freeHeat t l := by
  unfold freeHeat
  rw [← Real.exp_add]
  congr 1
  ring

theorem heatOp_hs {t : ℝ} (ht : 0 < t) : HS (heatOp t) := by
  have h := (hasSum_degrees (fun l => (freeHeat_pos (t+t) l).le)
    (free_heat_summable (by positivity))).summable
  refine h.congr (fun i => ?_)
  rw [heatOp_basis ht.le, norm_smul, basis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, freeHeat_add, sq]

/-- Heat-semigroup composition at the level of the absolutely convergent trace. -/
theorem form_heatOp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    form (heatOp s) (heatOp t) =
      ((∑' l : ℕ, (2 * (l : ℝ) + 1) * freeHeat (s+t) l : ℝ) : ℂ) := by
  have h := hasSum_degrees (fun l => (freeHeat_pos (s+t) l).le)
    (free_heat_summable (by positivity))
  rw [form, ← h.tsum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [heatOp_basis ht.le, map_smul, heatOp_basis hs.le, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, basis_norm, freeHeat_add]
  simp [mul_comm]

theorem form_heatOp_ne_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    form (heatOp s) (heatOp t) ≠ 0 := by
  rw [form_heatOp hs ht]
  exact_mod_cast (zero_lt_one.trans_le (free_trace_ge_one (add_pos hs ht))).ne'

private theorem diff_norm {δ t : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
    (ht : 0 < t) (k i : ℕ) :
    ‖(step δ ^ k - heatOp t) (basis i)‖^2 =
      (p i.sqrt δ ^ k - freeHeat t i.sqrt)^2 := by
  rw [sub_apply, step_pow_basis hδ hd, heatOp_basis ht.le, ← sub_smul, norm_smul,
    basis_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The spectral convergence theorem expressed as convergence of operators
in the Hilbert–Schmidt norm on the full harmonic space. -/
theorem step_heat_limit {δ : ℕ → ℝ} {r : ℕ → ℕ} {t : ℝ}
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    (∀ᶠ n in atTop, HS (step (δ n) ^ (2 * r n) - heatOp t)) ∧
    Tendsto (fun n => hsNorm (step (δ n) ^ (2 * r n) - heatOp t)) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop,
      HasSum (fun i => ‖(step (δ n) ^ (2 * r n) - heatOp t) (basis i)‖^2)
        (∑' l : ℕ, (2 * (l : ℝ) + 1) * (p l (δ n) ^ (2 * r n) - freeHeat t l)^2) := by
    filter_upwards [free_hs_eventual_summable ht hd clock, hδ,
      hd.eventually_le_const (show 0 < Real.pi/4 by positivity)] with n hs hn hu
    simp only [diff_norm hn hu ht]
    exact hasSum_degrees (fun _ => sq_nonneg _) hs
  have h := (free_hs_limit ht hd clock).sqrt
  rw [Real.sqrt_zero] at h
  exact ⟨he.mono (fun n hn => hn.summable),
    h.congr' (he.mono fun n hn => congrArg Real.sqrt hn.tsum_eq.symm)⟩

private theorem exp_remainder {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x^2 := by
  have h₁ := Real.add_one_le_exp (-x)
  have h₂ : Real.exp (-x) * (x + 1) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact Real.add_one_le_exp x
  exact ⟨by linarith only [h₁], by nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ hx]⟩

/-- A coefficient depending only on the degree of the initial harmonic. -/
def freeLocalCoeff (l : ℕ) : ℝ :=
  let a := (l : ℝ) * (l + 1 : ℝ)
  a / 24 + 3 * a^2 / 32 + a^2 / 4

theorem freeLocalCoeff_nonneg (l : ℕ) : 0 ≤ freeLocalCoeff l := by
  unfold freeLocalCoeff
  dsimp
  positivity

theorem free_pair_error (l : ℕ) (δ : ℝ)
    (hl : (l : ℝ) * (l + 1 : ℝ) * Real.sin (δ / 2)^2 ≤ 1) :
    |p l δ ^ 2 - freeHeat (2 * δ^2) l| ≤ freeLocalCoeff l * δ^4 := by
  let a := (l : ℝ) * (l + 1 : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ := p_pair_remainder l δ hl
  have h₂ := exp_remainder (show 0 ≤ a * δ^2 / 2 by positivity)
  rw [freeHeat, show -(2 * δ^2) * (l : ℝ) * (l+1 : ℝ) / 4 = -(a * δ^2 / 2)
    by unfold a; ring]
  change |p l δ ^ 2 - _| ≤ (a / 24 + 3 * a^2 / 32 + a^2 / 4) * δ^4
  have h₃ : 0 ≤ (a / 24 + 3 * a^2 / 32) * δ^4 := by positivity
  have h₄ : 0 ≤ a^2 * δ^4 := by positivity
  unfold a at *
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2, h₃], by linarith only [h₁.2, h₂.1, h₄]⟩

/-- Since the free heat multiplier lies in (0,1], the single-pair
estimate holds uniformly over the entire nonnegative heat orbit. -/
theorem heatOp_orbit_error (i : ℕ) {δ s : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4)
    (hs : 0 ≤ s) (hl : (i.sqrt : ℝ) * (i.sqrt + 1 : ℝ) * Real.sin (δ / 2)^2 ≤ 1) :
    ‖(step δ ^ 2) (heatOp s (basis i)) - heatOp (s + 2 * δ^2) (basis i)‖ ≤
      freeLocalCoeff i.sqrt * δ^4 := by
  rw [heatOp_basis hs, map_smul, step_pow_basis hδ hd,
    heatOp_basis (show 0 ≤ s + 2 * δ^2 by positivity), freeHeat_add, Complex.ofReal_mul,
    mul_smul, ← smul_sub, ← sub_smul, norm_smul, norm_smul, basis_norm, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (freeHeat_pos s i.sqrt)]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (freeHeat_le_one hs _))
    (free_pair_error i.sqrt δ hl)

theorem heatOp_local_error (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : ℕ,
      ‖(step (δ n) ^ 2) (heatOp (2 * ((j:ℝ) * (δ n)^2)) (basis i)) -
        heatOp (2 * (((j+1 : ℕ) : ℝ) * (δ n)^2)) (basis i)‖ ≤
          C * (δ n)^2 * ((δ n)^2 + |(0:ℝ) - 0|) := by
  refine ⟨freeLocalCoeff i.sqrt, freeLocalCoeff_nonneg _, ?_⟩
  filter_upwards [hδ, hd.eventually_le_const (show 0 < Real.pi/4 by positivity),
    hd.eventually (eventually_low i.sqrt)] with n hn hu hl
  intro j
  rw [show 2 * (((j+1 : ℕ) : ℝ) * (δ n)^2) = 2 * ((j:ℝ) * (δ n)^2) + 2 * (δ n)^2
    by push_cast; ring]
  apply (heatOp_orbit_error i hn hu (by positivity) hl).trans
  rw [sub_zero, abs_zero]
  exact le_of_eq (by ring)

end Pendulum.Spherical
