module

public import Sphere.Ladder
public import Sphere.LegDiff
public import Sphere.Expo

/-!
# Weighted estimates with bounded operators only

Smoothness of a vector v is expressed by writing v = W⁻ᵏ z, where W⁻ᵏ is
the bounded diagonal operator (1 + λₗ)⁻ᵏ. The statement `Maps k j X c`
says that X W⁻ᵏ = W⁻ʲ X' with ‖X'‖ ≤ c. Thus X takes the k-th
weighted space to the j-th one with norm at most c, and no unbounded
operator is needed.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Pendulum.Sphere
open Pendulum.Spherical

/-- The weight 1 + λ on the degree l. -/
def wt (l : ℕ) : ℝ := 1 + lam l

theorem wt_ge_one (l : ℕ) : 1 ≤ wt l := by
  have := lam_nonneg l
  unfold wt
  linarith

theorem wt_pos (l : ℕ) : 0 < wt l := lt_of_lt_of_le zero_lt_one (wt_ge_one l)

theorem lam_le_wt (l : ℕ) : lam l ≤ wt l := by
  unfold wt
  linarith

theorem wt_le_succ (l : ℕ) : wt l ≤ wt (l + 1) := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold wt lam
  push_cast
  nlinarith

theorem wt_succ_le (l : ℕ) : wt (l + 1) ≤ 2 * wt l := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold wt lam
  push_cast
  nlinarith [sq_nonneg ((l : ℝ) - 1)]

theorem wt_mono {l m : ℕ} (h : l ≤ m) : wt l ≤ wt m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (wt_le_succ _)

theorem deg_add_two_le (l : ℕ) : (l : ℝ) + 2 ≤ 2 * wt l := by
  have h1 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero l
  unfold wt lam
  nlinarith

theorem deg_add_two_sq_le (l : ℕ) : ((l : ℝ) + 2) ^ 2 ≤ 8 * wt l := by
  unfold wt lam
  nlinarith [sq_nonneg ((l : ℝ) - 1)]

theorem deg_add_three_sq_le (l : ℕ) : ((l : ℝ) + 3) ^ 2 ≤ 12 * wt l := by
  unfold wt lam
  nlinarith [sq_nonneg ((l : ℝ) - 1), sq_nonneg (l : ℝ)]

/-- The inverse k-th power of the weight. -/
def Wn (k : ℕ) : Op := dgd fun l => (wt l ^ k)⁻¹

theorem wn_bddR (k : ℕ) : BddR fun l => (wt l ^ k)⁻¹ :=
  ⟨1, fun l => by
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (wt_pos l).le k))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (wt_ge_one l))⟩

theorem Wn_norm (k : ℕ) : ‖Wn k‖ ≤ 1 :=
  dgd_norm_le zero_le_one fun l => by
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (wt_pos l).le k))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (wt_ge_one l))

theorem Wn_zero : Wn 0 = 1 := by
  rw [Wn, ← dgd_one]
  exact dgd_congr fun l => by simp

theorem Wn_add (j k : ℕ) : Wn j * Wn k = Wn (j + k) := by
  rw [Wn, Wn, dgd_mul (wn_bddR j) (wn_bddR k), Wn]
  exact dgd_congr fun l => by rw [pow_add, mul_inv]

theorem Wn_apply (k : ℕ) (v : Modes) (i : ℕ) :
    Wn k v i = (((wt (deg i) ^ k)⁻¹ : ℝ) : ℂ) * v i := dgd_apply (wn_bddR k) v i

/-- X takes the k-th weighted space to the j-th one with norm at most c. -/
def Maps (k j : ℕ) (X : Op) (c : ℝ) : Prop := ∃ X' : Op, ‖X'‖ ≤ c ∧ X * Wn k = Wn j * X'

namespace Maps
variable {k j i : ℕ} {X Y : Op} {c c' : ℝ}

theorem nonneg (h : Maps k j X c) : 0 ≤ c := by
  obtain ⟨X', h1, _⟩ := h
  exact (norm_nonneg _).trans h1

theorem norm_le (h : Maps k j X c) : ‖X * Wn k‖ ≤ c := by
  obtain ⟨X', h1, h2⟩ := h
  rw [h2]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (Wn_norm j)).trans h1)

theorem norm_le_zero (h : Maps 0 j X c) : ‖X‖ ≤ c := by
  have := h.norm_le
  rwa [Wn_zero, mul_one] at this

theorem mono (h : Maps k j X c) (hc : c ≤ c') : Maps k j X c' := by
  obtain ⟨X', h1, h2⟩ := h
  exact ⟨X', h1.trans hc, h2⟩

theorem mul (hX : Maps j i X c) (hY : Maps k j Y c') : Maps k i (X * Y) (c * c') := by
  obtain ⟨X', hx, ex⟩ := hX
  obtain ⟨Y', hy, ey⟩ := hY
  refine ⟨X' * Y', (norm_mul_le _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)), ?_⟩
  rw [mul_assoc, ey, ← mul_assoc, ex, mul_assoc]

theorem add (hX : Maps k j X c) (hY : Maps k j Y c') : Maps k j (X + Y) (c + c') := by
  obtain ⟨X', hx, ex⟩ := hX
  obtain ⟨Y', hy, ey⟩ := hY
  exact ⟨X' + Y', (norm_add_le _ _).trans (add_le_add hx hy), by rw [add_mul, ex, ey, mul_add]⟩

theorem sub (hX : Maps k j X c) (hY : Maps k j Y c') : Maps k j (X - Y) (c + c') := by
  obtain ⟨X', hx, ex⟩ := hX
  obtain ⟨Y', hy, ey⟩ := hY
  exact ⟨X' - Y', (norm_sub_le _ _).trans (add_le_add hx hy), by rw [sub_mul, ex, ey, mul_sub]⟩

theorem neg (hX : Maps k j X c) : Maps k j (-X) c := by
  obtain ⟨X', hx, ex⟩ := hX
  exact ⟨-X', by rwa [norm_neg], by rw [neg_mul, ex, mul_neg]⟩

theorem smul (z : ℂ) (hX : Maps k j X c) : Maps k j (z • X) (‖z‖ * c) := by
  obtain ⟨X', hx, ex⟩ := hX
  refine ⟨z • X', ?_, by rw [smul_mul_assoc, ex, mul_smul_comm]⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem rsmul (r : ℝ) (hX : Maps k j X c) : Maps k j ((r : ℂ) • X) (|r| * c) := by
  have := hX.smul (r : ℂ)
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- More smoothness may be assumed of the argument. -/
theorem left (n : ℕ) (hX : Maps k j X c) : Maps (k + n) j X c := by
  obtain ⟨X', hx, ex⟩ := hX
  refine ⟨X' * Wn n, (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Wn_norm n)).trans hx), ?_⟩
  rw [← Wn_add, ← mul_assoc, ex, mul_assoc]

/-- Less smoothness may be claimed of the value. -/
theorem right (n : ℕ) (hX : Maps k (j + n) X c) : Maps k j X c := by
  obtain ⟨X', hx, ex⟩ := hX
  refine ⟨Wn n * X', (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Wn_norm n)).trans hx), ?_⟩
  rw [ex, ← Wn_add, mul_assoc]

theorem of_comm (hc : X * Wn k = Wn k * X) (hn : ‖X‖ ≤ c) : Maps k k X c := ⟨X, hn, hc⟩

theorem one (k : ℕ) : Maps k k 1 1 := of_comm (by rw [one_mul, mul_one]) one_norm_le

end Maps

theorem maps_dgd {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ l, |f l| ≤ c) (k : ℕ) :
    Maps k k (dgd f) c :=
  Maps.of_comm (dgd_comm ⟨c, hf⟩ (wn_bddR k)) (dgd_norm_le hc hf)

theorem maps_dg {F : ℕ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ i, ‖F i‖ ≤ c) (k : ℕ) :
    Maps k k (dg F) c :=
  Maps.of_comm (dgd_dg_comm (wn_bddR k) ⟨c, hF⟩).symm (dg_norm_le hc hF)

/-- A multiplier growing at most as the j-th power of the weight costs j orders. -/
theorem maps_dgd_gain {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (hb : BddR f)
    (hf : ∀ l, |f l| ≤ c * wt l ^ j) (k : ℕ) : Maps (k + j) k (dgd f) c := by
  have hq : ∀ l, |f l / wt l ^ j| ≤ c := fun l => by
    rw [abs_div, abs_of_pos (pow_pos (wt_pos l) j), div_le_iff₀ (pow_pos (wt_pos l) j)]
    exact hf l
  refine ⟨dgd fun l => f l / wt l ^ j, dgd_norm_le hc hq, ?_⟩
  rw [Wn, Wn, dgd_mul hb (wn_bddR _), dgd_mul (wn_bddR _) ⟨c, hq⟩]
  refine dgd_congr fun l => ?_
  have := (wt_pos l).ne'
  rw [pow_add]
  field_simp

theorem maps_dg_gain {F : ℕ → ℂ} {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (hb : Bdd F)
    (hF : ∀ i, ‖F i‖ ≤ c * wt (deg i) ^ j) (k : ℕ) : Maps (k + j) k (dg F) c := by
  have hq : ∀ i, ‖F i * (((wt (deg i) ^ j)⁻¹ : ℝ) : ℂ)‖ ≤ c := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (wt_pos _).le j)), ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos (wt_pos _) j)]
    exact hF i
  refine ⟨dg fun i => F i * (((wt (deg i) ^ j)⁻¹ : ℝ) : ℂ), dg_norm_le hc hq, ?_⟩
  rw [Wn, Wn, dgd, dgd, dg_mul hb (wn_bddR _).bdd, dg_mul (wn_bddR _).bdd ⟨c, hq⟩]
  refine dg_congr fun i => ?_
  have := (wt_pos (deg i)).ne'
  rw [pow_add]
  push_cast
  field_simp

theorem ratio_bddR (k : ℕ) : BddR fun l => (wt (l + 1) / wt l) ^ k :=
  ⟨2 ^ k, fun l => by
    rw [abs_of_nonneg (pow_nonneg (div_nonneg (wt_pos _).le (wt_pos _).le) k)]
    exact pow_le_pow_left₀ (div_nonneg (wt_pos _).le (wt_pos _).le)
      ((div_le_iff₀ (wt_pos l)).mpr (wt_succ_le l)) k⟩

theorem maps_S (k : ℕ) : Maps k k S (2 ^ k) := by
  have hg : ∀ l, |(wt (l + 1) / wt l) ^ k| ≤ 2 ^ k := fun l => by
    rw [abs_of_nonneg (pow_nonneg (div_nonneg (wt_pos _).le (wt_pos _).le) k)]
    exact pow_le_pow_left₀ (div_nonneg (wt_pos _).le (wt_pos _).le)
      ((div_le_iff₀ (wt_pos l)).mpr (wt_succ_le l)) k
  refine ⟨S * dgd fun l => (wt (l + 1) / wt l) ^ k, ?_, ?_⟩
  · exact (norm_mul_le _ _).trans ((mul_le_mul S_norm (dgd_norm_le (by positivity) hg)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  · rw [← mul_assoc, Wn, dgd_mul_S (wn_bddR k), mul_assoc,
      dgd_mul (wn_bddR k).shift ⟨2 ^ k, hg⟩]
    congr 1
    refine dgd_congr fun l => ?_
    have h1 := (wt_pos l).ne'
    have h2 := (wt_pos (l + 1)).ne'
    rw [div_pow]
    field_simp

theorem maps_Sd (k : ℕ) : Maps k k Sd 1 := by
  have hg : ∀ l, |(wt l / wt (l + 1)) ^ k| ≤ 1 := fun l => by
    rw [abs_of_nonneg (pow_nonneg (div_nonneg (wt_pos _).le (wt_pos _).le) k)]
    exact pow_le_one₀ (div_nonneg (wt_pos _).le (wt_pos _).le)
      ((div_le_one (wt_pos _)).mpr (wt_le_succ l))
  refine ⟨dgd (fun l => (wt l / wt (l + 1)) ^ k) * Sd, ?_, ?_⟩
  · exact (norm_mul_le _ _).trans ((mul_le_mul (dgd_norm_le zero_le_one hg) Sd_norm
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  · rw [Wn, Sd_mul_dgd (wn_bddR k), ← mul_assoc, dgd_mul (wn_bddR k) ⟨1, hg⟩]
    congr 1
    refine dgd_congr fun l => ?_
    have h1 := (wt_pos l).ne'
    have h2 := (wt_pos (l + 1)).ne'
    rw [div_pow]
    field_simp

theorem maps_Jop (k : ℕ) : Maps k k Jop (2 ^ k + 1) := (maps_S k).add (maps_Sd k)

/-- The group generated by a weighted-bounded operator is weighted-bounded. -/
theorem maps_ex {k : ℕ} {X : Op} {c : ℝ} (hX : Maps k k X c) (s : ℝ) :
    Maps k k (ex X s) (Real.exp (c * |s|)) := by
  obtain ⟨X', hx, e⟩ := hX
  refine ⟨ex X' s, (ex_norm_le_abs X' s).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hx (abs_nonneg s))), ex_semiconj e s⟩

end Pendulum.Sphere
