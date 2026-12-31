module

public import Spherical.Block
public import Spherical.Semigroup

/-!
# Identification of the limit as the spherical rotor

For every real field the Dyson series converges to a strongly continuous
contraction semigroup. Its derivative at zero on mode (l,m) is the free
eigenvalue −l(l+1)/4 plus the bounded operator −b²(1−Z²)/16. Here Z is
the Jacobi matrix of multiplication by the polar cosine.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology

/-- A single positive mesh suffices to identify the evolution at all times. -/
def mesh (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem mesh_pos : ∀ᶠ n in atTop, 0 < mesh n :=
  Eventually.of_forall fun n => by unfold mesh; positivity

theorem rotor_initial (b : ℝ) (x : Modes) : rotor b 0 x = x := dysonOp_initial _ _

theorem rotor_contraction (b t : ℝ) : ‖rotor b t‖ ≤ 1 := dysonOp_norm _ _

theorem rotor_series (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Modes) :
    Tendsto (fun m => dysonTerm (potential b) m t x) atTop (𝓝 (rotor b t x)) := by
  have h := quotient_limit mesh_limit mesh_pos (tendsto_const_nhds (x := b))
  obtain ⟨C,hC⟩ := h.bound
  exact dysonOp_series mesh_limit mesh_pos (Eventually.of_forall fun n => pair_norm (mesh n) b)
    hC (mesh_pos.mono fun _ hn => pair_decompose hn b) h.point ht x

theorem rotor_continuous (b : ℝ) (x : Modes) :
    ContinuousOn (fun t => rotor b t x) (Set.Ici 0) := by
  have h := quotient_limit mesh_limit mesh_pos (tendsto_const_nhds (x := b))
  obtain ⟨C,hC⟩ := h.bound
  exact dysonOp_continuous mesh_limit mesh_pos (Eventually.of_forall fun n => pair_norm (mesh n) b)
    hC (mesh_pos.mono fun _ hn => pair_decompose hn b) h.point x

theorem rotor_add (b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rotor b (s+t) = rotor b s * rotor b t := by
  have h := quotient_limit mesh_limit mesh_pos (tendsto_const_nhds (x := b))
  obtain ⟨C,hC⟩ := h.bound
  exact dysonOp_add mesh_limit mesh_pos (Eventually.of_forall fun n => pair_norm (mesh n) b)
    hC (mesh_pos.mono fun _ hn => pair_decompose hn b) h.point hs ht

theorem rotor_duhamel (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Modes) :
    rotor b t x = heatOp t x + ∫ u in 0..t, rotor b (t-u) (potential b (heatOp u x)) := by
  have h := quotient_limit mesh_limit mesh_pos (tendsto_const_nhds (x := b))
  obtain ⟨C,hC⟩ := h.bound
  exact dysonOp_duhamel mesh_limit mesh_pos (Eventually.of_forall fun n => pair_norm (mesh n) b)
    hC (mesh_pos.mono fun _ hn => pair_decompose hn b) h.point ht x

/-- Uniqueness fixes the meaning of the heat operator independently of
any chosen approximating walk. -/
theorem rotor_unique (b : ℝ) {K : ℝ → Op}
    (hk : ∀ t, 0 ≤ t → ‖K t‖ ≤ 1)
    (hc : ∀ v : Modes, ContinuousOn (fun t => K t v) (Set.Ici 0))
    (he : ∀ t, 0 ≤ t → ∀ v : Modes,
      K t v = heatOp t v + ∫ u in 0..t, K (t-u) (potential b (heatOp u v)))
    {t : ℝ} (ht : 0 ≤ t) : K t = rotor b t :=
  duhamel_unique hk hc he ht

theorem rotor_generator (b : ℝ) (i : ℕ) :
    HasDerivWithinAt (fun t => rotor b t (basis i))
      ((-(i.sqrt:ℂ) * (i.sqrt+1) / 4) • basis i +
        (-(b:ℂ)^2 / 16) • ((1 - latitude^2 : Op) (basis i))) (Set.Ici 0) 0 := by
  have h := quotient_limit mesh_limit mesh_pos (tendsto_const_nhds (x := b))
  obtain ⟨C,hC⟩ := h.bound
  exact dysonOp_generator mesh_limit mesh_pos (Eventually.of_forall fun n => pair_norm (mesh n) b)
    hC (mesh_pos.mono fun _ hn => pair_decompose hn b) h.point i

theorem rotor_hs (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HS (rotor b t) ∧ hsNorm (rotor b t) ≤ smoothingBound t := by
  let r : ℕ → ℕ := fun n => ⌊t / (2 * mesh n ^ 2)⌋₊
  have h : Tendsto (fun n => 2 * ((r n : ℝ) * mesh n ^ 2)) atTop (𝓝 t) :=
    (floor_clock mesh_limit mesh_pos ht.le).congr' (Eventually.of_forall fun n => by dsimp [r]; ring)
  exact strong_hs
    ((pair_smooth ht mesh_limit mesh_pos (fun _ => b) h).mono fun n hn => hn (r n) (by omega))
    (pair_strong ht.le mesh_limit mesh_pos tendsto_const_nhds h)

/-- Both factors have square-summable columns at positive time, so the
diagonal sum defining the numerator is absolutely convergent. -/
theorem rotor_trace_summable (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Summable (fun i => inner ℂ (basis i) (rotor a s (rotor b t (basis i)))) :=
  (rotor_hs a hs).1.summable_form (rotor_hs b ht).1

/-- In the single-arc theorem the norm is taken on actual Hilbert–Schmidt
differences for all sufficiently late indices. -/
theorem block_hs {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, HS (pair (δ n) (b n) ^ r n) ∧ HS (pair (δ n) (b n) ^ r n - rotor b₀ t) := by
  let A := rotorArc ht hd hp hb clock
  filter_upwards [A.smoothing] with n hn
  exact ⟨(hn (r n) (by change r n ≤ 2 * r n; omega)).1,
    HS.closedSub (hn (r n) (by change r n ≤ 2 * r n; omega)).1 (rotor_hs _ ht).1⟩

/-- The high-mode tail used in §S38.11. The same constant works for all
fixed cutoffs, though the onset of the bound may depend on the cutoff. -/
theorem arc_tail {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}
    (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀))
    (clock : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∀ᶠ n in atTop,
      HS (pair (δ n) (b n) ^ r n * highModes L) ∧
      hsNorm (pair (δ n) (b n) ^ r n * highModes L) ≤ C / L := by
  let A := rotorArc ht hd hp hb clock
  refine ⟨A.M * (A.c * t + 2/(A.g*A.a)), ?_, ?_⟩
  · have := A.hc
    have := A.hg
    have := A.ha
    have := A.hM
    positivity
  intro L hL
  filter_upwards [block_hs ht hd hp hb clock, long_tail A identity_mark L hL] with n hh hh'
  refine ⟨hh.1.right _, ?_⟩
  simp only [word, one_mul] at hh'
  exact hh'

end Pendulum.Spherical
