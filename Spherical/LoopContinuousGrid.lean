module

public import Spherical.Geo
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chaining on dyadic meshes

A mesh of depth n has 2ⁿ adjacent increments. A geometric bound on the
largest increment, valid on all sufficiently fine meshes, gives a
continuous limit on the unit interval, even for discontinuous samples.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.LoopGrid
open Filter Topology Set

abbrev UnitTime := ↥(Icc (0 : ℝ) 1)

def tick (n k : ℕ) : ℝ := (k:ℝ) / 2^n

def index (n : ℕ) (x : UnitTime) : ℕ := ⌊(x:ℝ)*2^n⌋₊

theorem tick_mem (n : ℕ) {k : ℕ} (hk : k ≤ 2^n) : tick n k ∈ Icc (0:ℝ) 1 := by
  unfold tick
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast hk

theorem index_le (n : ℕ) (x : UnitTime) : index n x ≤ 2^n := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right x.2.2
    (by positivity : 0 ≤ (2:ℝ)^n))
  rw [one_mul, show (2:ℝ)^n = ((2^n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] at h
  simpa [index] using h

theorem tick_close (n : ℕ) (x : UnitTime) :
    |tick n (index n x) - (x:ℝ)| ≤ 1 / 2^n := by
  have h1 := Nat.floor_le (mul_nonneg x.2.1 (by positivity : 0 ≤ (2:ℝ)^n))
  have h2 := Nat.lt_floor_add_one ((x:ℝ)*2^n)
  have ht : tick n (index n x) ≤ (x:ℝ) := (div_le_iff₀ (by positivity)).mpr h1
  rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub, sub_le_comm]
  unfold tick index
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  linarith

theorem index_twice (n : ℕ) (x : UnitTime) :
    index (n+1) x = 2 * index n x ∨ index (n+1) x = 2 * index n x + 1 := by
  have u : (x:ℝ) * 2^(n+1) = 2 * ((x:ℝ) * 2^n) := by ring
  have hlo : 2 * index n x ≤ index (n+1) x := by
    apply Nat.le_floor
    rw [u]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg x.2.1 (by positivity))) (by norm_num)
  have hhi : index (n+1) x < 2 * index n x + 2 := by
    apply (Nat.floor_lt (mul_nonneg x.2.1 (by positivity))).mpr
    rw [u]
    push_cast
    unfold index
    linarith only [Nat.lt_floor_add_one ((x:ℝ)*2^n)]
  omega

theorem index_near {n : ℕ} {x y : UnitTime} (h : dist x y < 1 / 2^n) :
    index n x ≤ index n y + 1 := by
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have h' := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp ((le_abs_self _).trans_lt h)
  rw [sub_mul] at h'
  have h'' : index n x < index n y + 2 := by
    apply (Nat.floor_lt (mul_nonneg x.2.1 (by positivity))).mpr
    push_cast
    unfold index
    linarith only [h', Nat.lt_floor_add_one ((y:ℝ)*2^n)]
  omega

def sample (X : ℝ → Point) (x : UnitTime) (n : ℕ) : Point := X (tick n (index n x))

/-- The fourth moment argument uses 2 r⁴ > 1, while chaining needs r < 1. -/
def rate : ℝ := 9/10

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_lt : rate < 1 := by norm_num [rate]

def Good (X : ℝ → Point) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < 2^n →
    dist (X (tick n k)) (X (tick n (k+1))) ≤ rate^n

theorem diameter_bound (x y : Point) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq]
  have h := dist_le_norm_add_norm x.val y.val
  rw [point_norm, point_norm] at h
  norm_num at h
  exact h

private theorem scaled {X : ℝ → Point} (h : Good X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ), k < 2^n →
      dist (X (tick n k)) (X (tick n (k+1))) ≤ C * rate^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hp := rate_pos
  refine ⟨2 / rate^N,by positivity,?_⟩
  intro n k hk
  by_cases hn : N ≤ n
  · apply (hN n hn k hk).trans
    have hC : 1 ≤ 2 / rate^N :=
      (le_div_iff₀ (by positivity)).mpr (by
        rw [one_mul]
        exact (pow_le_one₀ hp.le rate_lt.le).trans (by norm_num))
    exact le_mul_of_one_le_left (by positivity) hC
  · refine (diameter_bound _ _).trans ?_
    calc (2:ℝ) = (2 / rate^N) * rate^N := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le rate_lt.le (by omega)) (by positivity)

private theorem nearby {X : ℝ → Point} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n k : ℕ), k < 2^n → dist (X (tick n k)) (X (tick n (k+1))) ≤ C * rate^n)
    {n : ℕ} {x y : UnitTime} (hxy : dist x y < 1 / 2^n) :
    dist (sample X x n) (sample X y n) ≤ C * rate^n := by
  have ha := index_near hxy
  have hb := index_near (show dist y x < 1 / 2^n by rwa [dist_comm])
  have h₁ := index_le n x
  have h₂ := index_le n y
  have hp := rate_pos
  unfold sample
  rcases lt_trichotomy (index n x) (index n y) with hlt | heq | hgt
  · rw [show index n y = index n x + 1 by omega]
    exact h n _ (by omega)
  · rw [heq,dist_self]
    positivity
  · rw [dist_comm,show index n x = index n y + 1 by omega]
    exact h n _ (by omega)

private theorem chain {X : ℝ → Point} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n k : ℕ), k < 2^n → dist (X (tick n k)) (X (tick n (k+1))) ≤ C * rate^n)
    (x : UnitTime) (n : ℕ) : dist (sample X x n) (sample X x (n+1)) ≤ C * rate^n := by
  have hstep : tick n (index n x) = tick (n+1) (2 * index n x) := by
    unfold tick
    push_cast
    rw [pow_succ]
    field_simp
  have hp := rate_pos
  unfold sample
  rw [hstep]
  rcases index_twice n x with heq|heq
  · rw [heq,dist_self]
    positivity
  · rw [heq]
    have h' := index_le (n+1) x
    exact (h _ _ (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le rate_lt.le (by omega)) hC)

theorem path_limit {X : ℝ → Point} (h : Good X) :
    ∃ Y : UnitTime → Point, Continuous Y ∧ ∀ x, Tendsto (sample X x) atTop (𝓝 (Y x)) := by
  obtain ⟨C,hC,hg⟩ := scaled h
  have hu := chain hC hg
  have hx (x : UnitTime) := cauchySeq_of_le_geometric _ _ rate_lt (hu x)
  choose Y hY using fun x => cauchySeq_tendsto_of_complete (hx x)
  refine ⟨Y,Metric.continuous_iff.2 ?_,hY⟩
  intro x ε hε
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul C
  rw [mul_zero] at hm
  have hb := hm.div_const (1-rate)
  rw [zero_div] at hb
  have ha := (hb.add hm).add hb
  rw [zero_add, zero_add] at ha
  obtain ⟨n,hn⟩ := (ha.eventually_lt_const hε).exists
  refine ⟨1 / 2^n,by positivity,?_⟩
  intro y hy
  apply lt_of_le_of_lt _ hn
  refine (dist_triangle4 _ (sample X y n) (sample X x n) _).trans ?_
  have htail (z : UnitTime) :=
    dist_le_of_le_geometric_of_tendsto _ _ rate_lt (hu z) (hY z) n
  rw [dist_comm (Y y)]
  exact add_le_add (add_le_add (htail y) (nearby hC hg hy)) (htail x)

end Pendulum.Spherical.LoopGrid
