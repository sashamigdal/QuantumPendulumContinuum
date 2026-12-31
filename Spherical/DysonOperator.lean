module

public import Spherical.DysonStrong
public import Spherical.Sections

/-!
# The limiting operator and its Hilbert–Schmidt bound

The expansion is intrinsically independent of the approximating sequence.
For the perturbations obtained as limits of scaled pair defects, the
Dyson iterates converge to a linear contraction. Uniform bounds on the
Hilbert–Schmidt norms of the powers pass to that limit on finite sections.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Finset

private theorem strong_contraction {A : ℕ → Op} {f : Modes → Modes}
    (ha : ∀ᶠ n in atTop, ‖A n‖ ≤ 1)
    (hf : ∀ x : Modes, Tendsto (fun n => A n x) atTop (𝓝 (f x))) :
    ∃ B : Op, ‖B‖ ≤ 1 ∧ ∀ x, B x = f x := by
  let F : Modes →ₗ[ℂ] Modes :=
    { toFun := f
      map_add' := by
        intro x y
        refine tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).add (hf y)) ?_
        exact Eventually.of_forall fun n => map_add (A n) x y
      map_smul' := by
        intro c x
        refine tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).const_smul c) ?_
        exact Eventually.of_forall fun n => map_smul (A n) c x }
  have h : ∀ x, ‖F x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto (hf x).norm (ha.mono fun _ hn => contraction hn x)
  exact ⟨F.mkContinuous 1 h, F.mkContinuous_norm_le zero_le_one h, fun _ => rfl⟩

/-- The strong limit of a uniformly Hilbert–Schmidt bounded sequence is
Hilbert–Schmidt with the same bound. -/
theorem strong_hs {A : ℕ → Op} {B : Op} {M : ℝ}
    (hs : ∀ᶠ n in atTop, HS (A n) ∧ hsNorm (A n) ≤ M)
    (hb : ∀ x : Modes, Tendsto (fun n => A n x) atTop (𝓝 (B x))) :
    HS B ∧ hsNorm B ≤ M := by
  apply hs_of_sections
  intro k
  have he (T : Op) : Real.sqrt (∑ i ∈ range k, ‖T (basis i)‖^2) = sectionNorm k T := by
    rw [← sectionNorm_sq, Real.sqrt_sq (sectionNorm_nonneg _ _)]
  have hlim := (tendsto_finsetSum (f := fun i n => ‖A n (basis i)‖^2) (range k)
    (fun i _ => (hb (basis i)).norm.pow 2)).sqrt
  simp only [he] at hlim
  exact le_of_tendsto hlim (hs.mono fun _ hn => (sectionNorm_le hn.1 _).trans hn.2)

/-- The contraction represented by the limit of the Dyson expansion. Set to
zero outside the class where that limit is a contraction. The theorem
`dysonOp_expansion` below proves that the expansion applies to all limits
of contractive pairs considered here. -/
def dysonOp (V : Op) (t : ℝ) : Op := by
  classical
  exact if h : ∃ B : Op, ‖B‖ ≤ 1 ∧ ∀ x, B x = dysonLimit V t x then h.choose else 0

theorem dysonOp_norm (V : Op) (t : ℝ) : ‖dysonOp V t‖ ≤ 1 := by
  unfold dysonOp
  split
  next h => exact h.choose_spec.1
  next => simp

private theorem dysonOp_apply {V : Op} {t : ℝ}
    (h : ∃ B : Op, ‖B‖ ≤ 1 ∧ ∀ x, B x = dysonLimit V t x) (x : Modes) :
    dysonOp V t x = dysonLimit V t x := by
  rw [dysonOp, dite_eq_left h]
  exact h.choose_spec.2 x

theorem dysonTerm_zero (m : ℕ) (t : ℝ) (x : Modes) :
    dysonTerm 0 m t x = heatOp t x := by
  induction m generalizing t x with
  | zero => rw [dysonTerm]
  | succ m ih => simp [dysonTerm, ih]

theorem dysonOp_zero {t : ℝ} (_ht : 0 ≤ t) : dysonOp 0 t = heatOp t := by
  have h (x : Modes) : dysonLimit 0 t x = heatOp t x := by
    unfold dysonLimit
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr'
      (Eventually.of_forall fun m => (dysonTerm_zero m t x).symm))
  apply ContinuousLinearMap.ext
  intro x
  exact (dysonOp_apply ⟨heatOp t, heatOp_norm t, fun y => (h y).symm⟩ x).trans (h x)

variable {δ : ℕ → ℝ} {P D : ℕ → Op} {V : Op} {C : ℝ}
  {r : ℕ → ℕ} {t : ℝ}

/-- Both the powers and the successive continuous Dyson approximants
converge strongly to the same contraction. -/
theorem dysonOp_expansion (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    (x : Modes) :
    Tendsto (fun n => (P n ^ r n) x) atTop (𝓝 (dysonOp V t x)) ∧
    Tendsto (fun m => dysonTerm V m t x) atTop (𝓝 (dysonOp V t x)) := by
  have hc := strong_contraction (A := fun n => P n ^ r n)
    (hP.mono fun _ hn => power_bound hn _) (dyson_strong hd hp hP hD he hv ht clock)
  rw [dysonOp_apply hc]
  exact dyson_convergence hd hp hP hD he hv ht clock x

theorem dysonOp_strong (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    (x : Modes) :
    Tendsto (fun n => (P n ^ r n) x) atTop (𝓝 (dysonOp V t x)) :=
  (dysonOp_expansion hd hp hP hD he hv ht clock x).1

theorem dysonOp_hs (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hP : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) (hD : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (he : ∀ᶠ n in atTop, P n = step (δ n)^2 + (2 * (δ n)^2) • D n)
    (hv : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (V x)))
    (ht : 0 ≤ t) (clock : Tendsto (fun n => (r n : ℝ) * (2 * (δ n)^2)) atTop (𝓝 t))
    {M : ℝ} (hs : ∀ᶠ n in atTop, HS (P n ^ r n) ∧ hsNorm (P n ^ r n) ≤ M) :
    HS (dysonOp V t) ∧ hsNorm (dysonOp V t) ≤ M :=
  strong_hs hs (dysonOp_strong hd hp hP hD he hv ht clock)

end Pendulum.Spherical
