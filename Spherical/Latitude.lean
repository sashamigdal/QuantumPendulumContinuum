module

public import Spherical.Step

/-!
# The cosine multiplier on the harmonic basis of the two-sphere

Flatten the index (l,m) to i = l² + l + m, with −l ≤ m ≤ l. Raising l
by one while retaining m sends i to i + 2l + 2. Multiplication by cos θ
in the normalized spherical-harmonic convention is the sum of a weighted
shift and its adjoint. All statements here use the infinite mode space.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap
open scoped InnerProductSpace

def up (i : ℕ) : ℕ := i + 2 * i.sqrt + 2

def magnetic (i : ℕ) : ℝ := (i:ℝ) - i.sqrt^2 - i.sqrt

theorem up_sqrt (i : ℕ) : (up i).sqrt = i.sqrt + 1 := by
  apply le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr ?_)) (Nat.le_sqrt.mpr ?_)
  · unfold up
    nlinarith [Nat.sqrt_le_add i]
  · unfold up
    nlinarith [Nat.sqrt_le i]

theorem up_injective : Function.Injective up := by
  intro i j h
  have hh := congrArg Nat.sqrt h
  rw [up_sqrt, up_sqrt] at hh
  unfold up at h
  omega

theorem magnetic_up (i : ℕ) : magnetic (up i) = magnetic i := by
  unfold magnetic
  rw [up_sqrt]
  unfold up
  push_cast
  ring

theorem magnetic_bound (i : ℕ) : magnetic i ^ 2 ≤ (i.sqrt:ℝ)^2 := by
  have h₁ : (i.sqrt:ℝ)*i.sqrt ≤ i := by exact_mod_cast Nat.sqrt_le i
  have h₂ : (i:ℝ) ≤ (i.sqrt:ℝ)*i.sqrt + i.sqrt + i.sqrt := by
    exact_mod_cast Nat.sqrt_le_add i
  unfold magnetic
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem edge (i : ℕ) (h : ¬ ∃ j, up j = i) : magnetic i ^ 2 = (i.sqrt:ℝ)^2 := by
  have he : i = i.sqrt * i.sqrt ∨ i = i.sqrt * i.sqrt + i.sqrt + i.sqrt := by
    by_contra hh
    have hl := Nat.sqrt_le i
    have hu := Nat.sqrt_le_add i
    apply h
    let j := i - 2 * i.sqrt
    have hp : 1 ≤ i.sqrt := by omega
    have hm : 2*i.sqrt ≤ i := by
      have : i.sqrt * i.sqrt < i := by omega
      have hn : 2 * i.sqrt ≤ i.sqrt * i.sqrt + 1 := by
        suffices hh : 2 * (i.sqrt:ℤ) ≤ (i.sqrt:ℤ) * i.sqrt + 1 by exact_mod_cast hh
        nlinarith [sq_nonneg ((i.sqrt:ℤ)-1)]
      omega
    have he : j.sqrt = i.sqrt - 1 := by
      have h₁ : (i.sqrt - 1) * (i.sqrt - 1) ≤ j := by
        have he : (i.sqrt - 1) * (i.sqrt - 1) + 2 * i.sqrt = i.sqrt * i.sqrt + 1 := by
          have hs : i.sqrt = i.sqrt - 1 + 1 := by omega
          conv => rhs; lhs; rw [hs]
          nlinarith [show i.sqrt - 1 + 1 = i.sqrt by omega]
        unfold j
        omega
      have h₂ : j < i.sqrt * i.sqrt := by unfold j; omega
      have := Nat.le_sqrt.mpr h₁
      have := Nat.sqrt_lt.mpr h₂
      omega
    refine ⟨j, ?_⟩
    rw [up, he]
    unfold j

    omega
  unfold magnetic
  rcases he with he | he
  · have h' : (i:ℝ) = (i.sqrt:ℝ)*i.sqrt := by exact_mod_cast he
    rw [h']
    ring
  · have h' : (i:ℝ) = (i.sqrt:ℝ)*i.sqrt + i.sqrt + i.sqrt := by exact_mod_cast he
    rw [h']
    ring

/-- Upward Jacobi coefficient. -/
def coeff (i : ℕ) : ℝ :=
  Real.sqrt ((((i.sqrt:ℝ)+1)^2 - magnetic i ^ 2) /
    ((2*i.sqrt+1:ℝ) * (2*i.sqrt+3:ℝ)))

/-- Square of the downward coefficient, including the two extremal m values. -/
def downSq (i : ℕ) : ℝ :=
  ((i.sqrt:ℝ)^2 - magnetic i ^ 2) / ((2*i.sqrt-1:ℝ) * (2*i.sqrt+1:ℝ))

theorem coeff_sq (i : ℕ) :
    coeff i ^ 2 = (((i.sqrt:ℝ)+1)^2 - magnetic i ^ 2) /
      ((2*i.sqrt+1:ℝ) * (2*i.sqrt+3:ℝ)) := by
  unfold coeff
  have hn := Nat.cast_nonneg (α := ℝ) i.sqrt
  exact Real.sq_sqrt (div_nonneg (by nlinarith [magnetic_bound i]) (by positivity))

theorem coeff_nonneg (i : ℕ) : 0 ≤ coeff i := Real.sqrt_nonneg _

theorem coeff_le (i : ℕ) : coeff i ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [coeff_sq, one_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg (magnetic i), Nat.cast_nonneg (α := ℝ) i.sqrt]

theorem downSq_up (i : ℕ) : downSq (up i) = coeff i ^ 2 := by
  rw [downSq, up_sqrt, magnetic_up, coeff_sq]
  push_cast
  ring

theorem downSq_edge (i : ℕ) (h : ¬ ∃ j, up j = i) : downSq i = 0 := by
  rw [downSq, edge i h, sub_self, zero_div]

theorem downSq_bounds (i : ℕ) : 0 ≤ downSq i ∧ downSq i ≤ 1 := by
  by_cases h : ∃ j, up j = i
  · obtain ⟨j,rfl⟩ := h
    rw [downSq_up]
    exact ⟨sq_nonneg _, pow_le_one₀ (coeff_nonneg _) (coeff_le _)⟩
  · rw [downSq_edge i h]; norm_num

theorem norm_of_coord_bound (A : Op) (f : ℕ → ℕ) (hf : Function.Injective f)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ v i, ‖A v i‖ ≤ c * ‖v (f i)‖) : ‖A‖ ≤ c := by
  apply opNorm_le_bound _ hc
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (parseval _).tsum_eq, mul_pow, ← (parseval _).tsum_eq, ←
    (parseval _).summable.tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj f hf (fun _ _ => by positivity) (fun i => ?_)
    (parseval _).summable ((parseval _).summable.mul_left _)
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h v i) 2

private theorem lower_coord (v : Modes) (i : ℕ) :
    ‖(coeff i : ℂ) * v (up i)‖ ≤ ‖v (up i)‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le i)

def lower : Op :=
  let A : Modes →ₗ[ℂ] Modes :=
    { toFun := fun v => ⟨fun i => (coeff i : ℂ) * v (up i), by
        apply Memℓp.of_summable (by simp)
        simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
        exact Summable.of_nonneg_of_le (fun i => sq_nonneg _)
          (fun i => pow_le_pow_left₀ (norm_nonneg _) (lower_coord v i) 2)
          ((parseval v).summable.comp_injective up_injective)⟩
      map_add' := fun v w => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun c v => lp.ext (funext fun i => mul_left_comm _ c _) }
  A.mkContinuous 1 fun v => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg v)
    rw [← (parseval _).tsum_eq, ← (parseval v).tsum_eq]
    exact Summable.tsum_le_tsum_of_inj up up_injective (fun _ _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (lower_coord v i) 2)
      (parseval _).summable (parseval _).summable

theorem lower_apply (v : Modes) (i : ℕ) :
    lower v i = (coeff i : ℂ) * v (up i) := rfl

theorem lower_norm : ‖lower‖ ≤ 1 :=
  norm_of_coord_bound _ up up_injective _ zero_le_one (fun v i => by
    rw [one_mul]; exact lower_coord v i)

def raise : Op := adjoint lower

/-- Harmonic representation of multiplication by cos θ. -/
def latitude : Op := lower + raise

theorem latitude_adjoint : adjoint latitude = latitude := by
  rw [latitude, raise, map_add, adjoint_adjoint, add_comm]

theorem latitude_norm : ‖latitude‖ ≤ 2 := by
  have hr : ‖raise‖ ≤ 1 := by rw [raise, LinearIsometryEquiv.norm_map]; exact lower_norm
  exact (norm_add_le lower raise).trans (by linarith [lower_norm])

theorem raise_basis (i : ℕ) : raise (basis i) = (coeff i : ℂ) • basis (up i) := by
  apply ext_inner_right ℂ
  intro v
  rw [raise, adjoint_inner_left, inner_smul_left]
  simp [basis, lp.inner_single_left, RCLike.inner_apply, lower_apply]

theorem lower_basis_up (i : ℕ) : lower (basis (up i)) = (coeff i : ℂ) • basis i := by
  apply lp.ext
  funext j
  change lower (basis (up i)) j = (coeff i : ℂ) * basis i j
  rw [lower_apply]
  by_cases h : j = i
  · subst j; simp [basis, lp.single_apply]
  · simp [basis, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _
      (show up j ≠ up i from fun h' => h (up_injective h'))]

theorem lower_basis_edge (i : ℕ) (h : ¬ ∃ j, up j = i) : lower (basis i) = 0 := by
  apply lp.ext
  funext j
  change lower (basis i) j = 0
  rw [lower_apply, basis, lp.single_apply_ne _ _ _ (show up j ≠ i from fun e => h ⟨j,e⟩),
    mul_zero]

theorem latitude_basis (i : ℕ) :
    latitude (basis i) = lower (basis i) + (coeff i : ℂ) • basis (up i) := by
  rw [latitude, add_apply, raise_basis]

end Pendulum.Spherical
