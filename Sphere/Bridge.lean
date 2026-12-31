module

public import Harmonic
public import Sphere.Final

/-!
# The statements of the spherical model

The definitions of `Harmonic.lean` give each operator by its action on the
coefficients. Here they are identified with the operators constructed in
the proof, and the results are restated for them.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Harmonic
open Pendulum.Spherical Pendulum.Sphere Filter Topology

theorem ofCoord_eq {F : Modes → ℕ → ℂ} {A : Op} (h : ∀ v i, A v i = F v i) : ofCoord F = A := by
  have hex : ∃ A : Modes →L[ℂ] Modes, ∀ v i, A v i = F v i := ⟨A, h⟩
  rw [ofCoord, dite_eq_left hex]
  exact op_ext fun v i => (hex.choose_spec v i).trans (h v i).symm

theorem legendre_eq (δ : ℝ) : ∀ l : ℕ, legendre l (Real.cos δ) = p l δ
  | 0 => by rw [legendre, p_zero]
  | 1 => by rw [legendre, p_one]
  | l + 2 => by
    have h := p_recur l δ
    rw [legendre, legendre_eq δ (l + 1), legendre_eq δ l, div_eq_iff (by positivity)]
    push_cast
    linear_combination (-1 : ℝ) * h

theorem raise_eq (i : ℕ) : raise i = a i := by
  have h1 : i.sqrt ^ 2 ≤ i := Nat.sqrt_le' i
  have h2 : i ≤ (i.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' i).le
  unfold raise a aSq deg
  congr 1
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

theorem lower_eq (j : ℕ) : lower j = c j := by
  have h1 : j.sqrt ^ 2 ≤ j := Nat.sqrt_le' j
  have h3 : j ≤ j.sqrt ^ 2 + 2 * j.sqrt := by
    have := Nat.sqrt_le_add j
    nlinarith
  rcases Nat.eq_zero_or_pos j.sqrt with h | h
  · have hj : j = 0 := Nat.sqrt_eq_zero.mp h
    subst hj
    simp [lower, c, cSq, deg]
  · have h4 : 1 ≤ 2 * j.sqrt := by omega
    unfold lower c cSq deg
    congr 1
    push_cast [Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_sub h4]
    ring

theorem lam_cast (l : ℕ) : ((l * (l + 1) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = lam l := by
  unfold lam
  push_cast
  ring

theorem step_eq {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) : step δ = Spherical.step δ :=
  ofCoord_eq fun v i => by rw [step_apply δ hδ hd, legendre_eq]

theorem cosTheta_eq : cosTheta = Jop :=
  ofCoord_eq fun v i => by
    change S v i + Sd v i = (lower i : ℂ) * v (down i) + (raise i : ℂ) * v (up i)
    rw [S_apply, Sd_apply, raise_eq, lower_eq]
    rfl

theorem phase_eq (b : ℝ) : phase b = U b := by
  rw [phase, cosTheta_eq]
  rfl

theorem pair_eq (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) : pair b δ = pairOp b δ := by
  rw [pair, phase_eq, phase_eq, step_eq hδ hd]
  rfl

theorem laplaceCut_eq (n : ℕ) : laplaceCut n = LamN n :=
  ofCoord_eq fun v i => by
    rw [LamN, dgd_apply (lamN_bddR n), lam_cast, lam_cast]
    rfl

theorem potential_eq (b : ℝ) : potential b = Vp b := by
  rw [potential, cosTheta_eq]
  rfl

theorem highCut_eq (L : ℕ) : highCut L = highModes L :=
  ofCoord_eq fun v i => highModes_apply L v i

theorem cut_exp_eq (n : ℕ) (b s : ℝ) :
    NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) = Kn n b s := by
  rw [laplaceCut_eq, potential_eq]
  rfl

theorem heat_eq (b s : ℝ) : heat b s = Sphere.heat b s := by
  have e : ∀ K : Modes →L[ℂ] Modes,
      (∀ v : Modes, Tendsto
        (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop (𝓝 (K v))) ↔
      ∀ v : Spherical.Modes, Tendsto (fun n => Kn n b s v) atTop (𝓝 (K v)) := by
    intro K
    simp only [cut_exp_eq]
    rfl
  by_cases h : ∃ K : Op, ∀ v : Spherical.Modes, Tendsto (fun n => Kn n b s v) atTop (𝓝 (K v))
  · have h' : ∃ K : Modes →L[ℂ] Modes, ∀ v : Modes, Tendsto
        (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop
        (𝓝 (K v)) := (exists_congr e).mpr h
    have e1 : heat b s = h'.choose := dite_eq_left h'
    have e2 : Sphere.heat b s = h.choose := dite_eq_left h
    rw [e1, e2]
    exact ContinuousLinearMap.ext fun v =>
      tendsto_nhds_unique ((e _).mp h'.choose_spec v) (h.choose_spec v)
  · have h' : ¬ ∃ K : Modes →L[ℂ] Modes, ∀ v : Modes, Tendsto
        (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop
        (𝓝 (K v)) := fun hK => h ((exists_congr e).mp hK)
    have e1 : heat b s = 0 := dite_eq_right h'
    have e2 : Sphere.heat b s = 0 := dite_eq_right h
    rw [e1, e2]

instance : Nontrivial Modes := inferInstanceAs (Nontrivial Spherical.Modes)

/-- The operators of the model are bounded and act as prescribed, and the
heat operators exist as strong limits. -/
theorem harmonic_model :
    (∀ δ : ℝ, 0 < δ → δ ≤ Real.pi / 4 → ∀ (v : Modes) (i : ℕ),
      step δ v i = (legendre i.sqrt (Real.cos δ) : ℂ) * v i) ∧
    (∀ (v : Modes) (i : ℕ),
      cosTheta v i = (lower i : ℂ) * v (down i) + (raise i : ℂ) * v (up i)) ∧
    (∀ (n : ℕ) (v : Modes) (i : ℕ), laplaceCut n v i =
      ((min ((i.sqrt : ℝ) * (i.sqrt + 1) / 4) ((n : ℝ) * (n + 1) / 4) : ℝ) : ℂ) * v i) ∧
    (∀ (L : ℕ) (v : Modes) (i : ℕ), highCut L v i = if i < L * L then 0 else v i) ∧
    (∀ b s : ℝ, 0 ≤ s → ∀ v : Modes, Tendsto
      (fun n => NormedSpace.exp ((s : ℂ) • -(laplaceCut n + potential b)) v) atTop
      (𝓝 (heat b s v))) := by
  refine ⟨fun δ hδ hd v i => ?_, fun v i => ?_, fun n v i => ?_, fun L v i => ?_,
    fun b s hs v => ?_⟩
  · rw [step_eq hδ hd, step_apply δ hδ hd, legendre_eq]
  · rw [cosTheta_eq]
    change S v i + Sd v i = (lower i : ℂ) * v (down i) + (raise i : ℂ) * v (up i)
    rw [S_apply, Sd_apply, raise_eq, lower_eq]
    rfl
  · rw [laplaceCut_eq, LamN, dgd_apply (lamN_bddR n)]
    rfl
  · rw [highCut_eq]
    exact highModes_apply L v i
  · simp only [cut_exp_eq, heat_eq]
    exact heat_tendsto b hs v

/-- A weaker norm bound sufficient for convergence. See SphereTransfers for S38.22. -/
theorem sphere_pair_bound {b B δ : ℝ} (hb : |b| ≤ B) (hδ : 0 < δ) (hd : δ ≤ Real.pi / 4) :
    ‖pair b δ - step δ ^ 2‖ ≤ (4 * B + 11 * B ^ 2 + 14 * B ^ 3 + 13 * B ^ 4) * δ ^ 2 := by
  rw [pair_eq b hδ hd, step_eq hδ hd]
  exact pair_norm hb hδ hd

/-- The hypotheses of the long product hold for the spherical walk: the
Hilbert–Schmidt calculus and all the estimates of §§S38.6–11. -/
theorem sphere_estimates {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    ∃ H : Calculus Modes, H.S = HS ∧ H.size = hsNorm ∧ H.e = basis ∧ H.Q = highCut ∧
      H.count = (fun L => L * L) ∧ H.form = trace2 ∧
      Nonempty (Estimates H heat (fun n => pair (b n) (δ n)) (fun n => step (δ n) ^ 2)
        r δ b t b₀) := by
  have hrange : ∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ Real.pi / 4 :=
    hpos.and (hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity))
  refine ⟨sphereCalc, rfl, rfl, rfl, funext fun L => (highCut_eq L).symm, rfl, rfl, ⟨?_⟩⟩
  have e : (heat : ℝ → ℝ → Modes →L[ℂ] Modes) = Sphere.heat :=
    funext fun b => funext fun s => heat_eq b s
  rw [e]
  exact sphereEstimates (hrange.mono fun n hn => pair_eq (b n) hn.1 hn.2)
    (hrange.mono fun n hn => by rw [step_eq hn.1 hn.2]) ht hpos hd hb clock

/-- Theorem S38.5 for the spherical walk: the long product of pairs converges
to the heat operator in the Hilbert–Schmidt norm. -/
theorem sphere_block_limit {r : ℕ → ℕ} {δ b : ℕ → ℝ} {t b₀ : ℝ} (ht : 0 < t)
    (hpos : ∀ᶠ n in atTop, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n) ^ 2)) atTop (𝓝 t)) :
    Tendsto (fun n => hsNorm (pair (b n) (δ n) ^ r n - heat b₀ t)) atTop (𝓝 0) := by
  obtain ⟨H, _, hsize, _, _, _, _, ⟨D⟩⟩ := sphere_estimates ht hpos hd hb clock
  have h := block_limit D ht hd hb clock
  rwa [hsize] at h

/-- Theorem S38.4 for the spherical walk, with no analytic hypothesis: both
traces converge, the free trace is eventually nonzero and the ratio converges. -/
theorem sphere_limit {N m : ℕ → ℕ} {δ h : ℕ → ℝ} {x ξ h₀ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hle : ∀ᶠ n in atTop, m n ≤ N n) (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (N n) * δ n) atTop (𝓝 ξ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (walkTrace N m δ h) atTop (𝓝 (heatPair x ξ h₀)) ∧
    Tendsto (freeWalkTrace N m δ) atTop (𝓝 (heatPair x ξ 0)) ∧
    (∀ᶠ n in atTop, freeWalkTrace N m δ n ≠ 0) ∧
    Tendsto (fun n => walkTrace N m δ h n / freeWalkTrace N m δ n) atTop
      (𝓝 (heatPair x ξ h₀ / heatPair x ξ 0)) := by
  have hd : Tendsto δ atTop (𝓝 0) := (arc_scaling hN hx hξ hm hs).1
  have hrange : ∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ Real.pi / 4 :=
    (step_eventually_pos hξ hs).and
      (hd.eventually_le_const (show (0 : ℝ) < Real.pi / 4 by positivity))
  have ew : walkTrace N m δ h =ᶠ[atTop] Sphere.walkTrace N m δ h := by
    filter_upwards [hrange] with n hn
    simp only [walkTrace, Sphere.walkTrace, fun b => pair_eq b hn.1 hn.2, phase_eq,
      step_eq hn.1 hn.2]
    rfl
  have ef : freeWalkTrace N m δ =ᶠ[atTop] Sphere.freeWalkTrace N m δ := by
    filter_upwards [hrange] with n hn
    simp only [freeWalkTrace, Sphere.freeWalkTrace, step_eq hn.1 hn.2]
    rfl
  have ep : ∀ k : ℝ, heatPair x ξ k = Sphere.heatPair x ξ k := fun k => by
    simp only [heatPair, Sphere.heatPair, heat_eq]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := Sphere.sphere_limit hN he hle hx hy hξ hm hs hh
  rw [ep, ep]
  refine ⟨h1.congr' ew.symm, h2.congr' ef.symm, ?_, h4.congr' ?_⟩
  · filter_upwards [h3, ef] with n hn hf
    rw [hf]
    exact hn
  · filter_upwards [ew, ef] with n h1 h2
    rw [h1, h2]

/-- The limiting free pairing is the sum of exp(−ξ² l(l+1)/4) over the
harmonics, that is ∑ (2l+1) exp(−ξ² l(l+1)/4). -/
theorem free_pairing {x ξ : ℝ} (hx : 0 < x) (hy : x < 1) (hξ : 0 < ξ) :
    heatPair x ξ 0 =
      ((∑' i : ℕ, Real.exp (-(ξ ^ 2 * ((i.sqrt : ℝ) * (i.sqrt + 1) / 4))) : ℝ) : ℂ) := by
  have h := heatTrace_zero hx hy hξ
  have e : heatPair x ξ 0 = heatTrace sphereCalc Sphere.heat x ξ 0 := by
    simp only [heatPair, heat_eq]
    rfl
  rw [e, h]
  rfl

end Pendulum.Harmonic
