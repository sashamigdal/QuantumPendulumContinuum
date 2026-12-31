module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The two arcs of a spherical walk
The operator argument of Supplement §S38.17, ported from revision 87.
The application in `Continuum.lean` samples a reference orbit continuous
at the final time, computes both arc times and fields, and uses the same
free step in the pairs and at their join.
-/
@[expose] public section
open Filter Topology
namespace Pendulum
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
local notation "Op" => E →L[ℂ] E

theorem triangle {F : Type} [NormedAddCommGroup F] (a b c : F) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

omit [Nontrivial E] in
theorem contraction {P : Op} (hp : ‖P‖ ≤ 1) (x : E) : ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg x))

theorem power_bound {P : Op} (hp : ‖P‖ ≤ 1) (k : ℕ) : ‖P^k‖ ≤ 1 :=
  (norm_pow_le P k).trans (pow_le_one₀ (norm_nonneg _) hp)

theorem power_difference {P R : Op} (hp : ‖P‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    (k : ℕ) : ‖P^k - R^k‖ ≤ k * ‖P - R‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul]
    refine (triangle _ (P * R^k) _).trans (add_le_add ?_ ?_)
    · rw [← mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans ih)
    · rw [← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (power_bound hr k))

omit [Nontrivial E] in
theorem follow_orbit {P : Op} (hp : ‖P‖ ≤ 1) (v : ℕ → E) {d : ℝ}
    (r : ℕ) (h : ∀ j < r, ‖P (v j) - v (j+1)‖ ≤ d) :
    ‖(P^r) (v 0) - v r‖ ≤ r*d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    refine (triangle _ (P (v r)) _).trans (add_le_add ?_ (h r (Nat.lt_succ_self _)))
    rw [← map_sub]
    exact (contraction hp _).trans (ih fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- A comparison array for one column, with the endpoint limit supplied.
In §S38.11 the reference vectors are samples of a continuous heat orbit.
The abstract array here need only satisfy the four conditions below. -/
structure Consistent (P : ℕ → Op) (r : ℕ → ℕ) (x y : E) where
  v : ℕ → ℕ → E
  d : ℕ → ℝ
  initial : ∀ n, v n 0 = x
  localError : ∀ᶠ n in atTop, ∀ j < r n, ‖P n (v n j) - v n (j+1)‖ ≤ d n
  small : Tendsto (fun n => (r n : ℝ)*d n) atTop (𝓝 0)
  endTime : Tendsto (fun n => v n (r n)) atTop (𝓝 y)

omit [Nontrivial E] in
theorem column {P : ℕ → Op} {r : ℕ → ℕ} {x y : E} (C : Consistent P r x y)
    (hp : ∀ᶠ n in atTop, ‖P n‖ ≤ 1) :
    Tendsto (fun n => (P n ^ r n) x) atTop (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := C.small.add (tendsto_iff_norm_sub_tendsto_zero.mp C.endTime)
  rw [zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hp, C.localError] with n h1 h2
  have hg := follow_orbit h1 (C.v n) (r n) h2
  rw [C.initial] at hg
  exact (triangle _ (C.v n (r n)) _).trans (add_le_add hg le_rfl)

theorem geometric {u g : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g) (hs : u ≤ 1 - g)
    (k : ℕ) : u ^ k * (1 + k*g) ≤ 1 := by
  have hu' : u * (1 + g) ≤ 1 := by nlinarith
  refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ g) k)
    (pow_nonneg hu k)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hu'

theorem short_time {r L : ℕ} (hL : 2 ≤ L) (hr : 2 * L ≤ r)
    {a b τ : ℝ} (hτ : 0 ≤ τ) (ha : a ≤ r*τ) (hb : r*τ ≤ b) :
    2*(r/L) ≤ r ∧ a ≤ 2*((r/L : ℕ) : ℝ)*L*τ ∧ ((r/L : ℕ) : ℝ)*L*τ ≤ b := by
  have hq := Nat.div_mul_le_self r L
  have ht := Nat.div_add_mod r L
  have hm := Nat.mod_lt r (by omega : 0 < L)
  rw [Nat.mul_comm L (r/L)] at ht
  have hh : r ≤ 2 * (r/L) * L := by rw [mul_assoc]; omega
  exact ⟨by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ hL).trans hq,
    ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hτ),
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hτ).trans hb⟩


/-- Transfer the free geometric bound to the short product of k perturbed
pairs, using the one-pair error and contractivity (§S38.11). -/
theorem tail_bound {P R Q : Op} {k L : ℕ} {τ a b c g u : ℝ}
    (hL : 0 < (L:ℝ)) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 < g) (ht : 0 ≤ τ)
    (hl : a ≤ 2*(k:ℝ)*L*τ) (hb : (k:ℝ)*L*τ ≤ b)
    (hp : ‖P‖ ≤ 1) (hr : ‖R‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hd : ‖P-R‖ ≤ c*τ)
    (hu : 0 ≤ u) (hs : u ≤ 1 - g*(L:ℝ)^2*τ) (hf : ‖R^k * Q‖ ≤ u^k) :
    ‖P^k * Q‖ ≤ (c*b + 2/(g*a)) / L := by
  have hm : ‖P^k * Q - R^k * Q‖ ≤ c*b / L := by
    rw [← sub_mul]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans
      ((power_difference hp hr k).trans ?_))
    refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k)).trans ?_
    rw [le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hb hc]
  have ht' : u^k ≤ (2/(g*a))/L := by
    rw [le_div_iff₀ hL, le_div_iff₀ (mul_pos hg ha)]
    have ht1 := geometric hu (by positivity : 0 ≤ g*(L:ℝ)^2*τ) hs k
    have hi := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ u^k*g*L)
    linarith only [hi,ht1,pow_nonneg hu k]
  rw [add_div]
  simpa using (triangle (P^k * Q) (R^k * Q) 0).trans
    (add_le_add hm (by simpa using hf.trans ht'))

/-- The inequalities and identities used for the trace argument. In the
spherical model S denotes Hilbert–Schmidt membership, size is its norm on
that class, Q L retains degrees ≥ L, and form A B is Tr(A B). These
interpretations are supplied analytically in §§S38.1 and S38.17. -/
structure Calculus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  S : (E →L[ℂ] E) → Prop
  size : (E →L[ℂ] E) → ℝ
  e : ℕ → E
  Q : ℕ → (E →L[ℂ] E)
  count : ℕ → ℕ
  form : (E →L[ℂ] E) → (E →L[ℂ] E) → ℂ
  pos : ∀ A, 0 ≤ size A
  cut : ∀ L, ‖Q L‖ ≤ 1
  closedSub : ∀ {A B}, S A → S B → S (A-B)
  left : ∀ {A}, S A → ∀ X, S (X*A)
  right : ∀ {A}, S A → ∀ X, S (A*X)
  leftBound : ∀ {A}, S A → ∀ X, size (X*A) ≤ ‖X‖ * size A
  rightBound : ∀ {A}, S A → ∀ X, size (A*X) ≤ size A * ‖X‖
  split : ∀ {A B}, S A → S B → ∀ L, size (A-B) ≤
    (∑ i ∈ Finset.range (count L), ‖A (e i) - B (e i)‖) + size (A*Q L) + size (B*Q L)
  vanish : ∀ {A}, S A → Tendsto (fun L => size (A*Q L)) atTop (𝓝 0)
  subL : ∀ {A B C}, S A → S B → S C → form (A-B) C = form A C - form B C
  subR : ∀ {A B C}, S A → S B → S C → form A (B-C) = form A B - form A C
  schwarz : ∀ {A B}, S A → S B → ‖form A B‖ ≤ size A * size B

/-- Data for one long product. The application takes τ = δ², P the gauged
pair, R the free pair and K the limiting heat operator. The free estimate
is eventual for each fixed cutoff, with a common g. -/
structure Arc (H : Calculus E) where
  P : ℕ → Op
  R : ℕ → Op
  r : ℕ → ℕ
  τ : ℕ → ℝ
  K : Op
  a : ℝ
  b : ℝ
  c : ℝ
  g : ℝ
  M : ℝ
  ha : 0 < a
  hc : 0 ≤ c
  hg : 0 < g
  hM : 0 ≤ M
  large : Tendsto r atTop atTop
  scale : ∀ᶠ n in atTop, 0 ≤ τ n ∧ a ≤ r n * τ n ∧ r n * τ n ≤ b
  pair : ∀ᶠ n in atTop, ‖P n‖ ≤ 1 ∧ ‖R n‖ ≤ 1 ∧ ‖P n - R n‖ ≤ c * τ n
  free : ∀ L : ℕ, 2 ≤ L → ∀ᶠ n in atTop, ∃ u : ℝ, 0 ≤ u ∧
    u ≤ 1 - g * (L:ℝ)^2 * τ n ∧ ∀ k : ℕ, ‖R n ^ k * H.Q L‖ ≤ u^k
  smoothing : ∀ᶠ n in atTop, ∀ j : ℕ, r n ≤ 2*j →
    H.S (P n ^ j) ∧ H.size (P n ^ j) ≤ M
  heat : H.S K
  test : ∀ i, Consistent P r (H.e i) (K (H.e i))

/-- Eventually contractive operators tending strongly to the identity. -/
structure Mark (X : ℕ → Op) : Prop where
  bound : ∀ᶠ n in atTop, ‖X n‖ ≤ 1
  strong : ∀ x : E, Tendsto (fun n => X n x) atTop (𝓝 x)

variable {H : Calculus E} (A : Arc H)
/-- Apply the optional join on the left of the long product. -/
def word (X : ℕ → Op) (n : ℕ) := X n * A.P n ^ A.r n

omit [Nontrivial E] in
theorem long_class {X : ℕ → Op} (hx : Mark X) :
    ∀ᶠ n in atTop, H.S (word A X n) ∧ H.size (word A X n) ≤ A.M := by
  filter_upwards [A.smoothing,hx.bound] with n hs hb
  obtain ⟨hh,hm⟩ := hs (A.r n) (by omega)
  exact ⟨H.left hh _, (H.leftBound hh _).trans ((mul_le_of_le_one_left
    (H.pos _) hb).trans hm)⟩

/-- The high-degree tail for each fixed L ≥ 2. Reserve ⌊r/L⌋ pairs for
the operator norm estimate and use smoothing on the remaining pairs. -/
theorem long_tail {X : ℕ → Op} (hx : Mark X) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ n in atTop, H.size (word A X n * H.Q L) ≤
      A.M * (A.c * A.b + 2/(A.g*A.a)) / L := by
  filter_upwards [A.scale,A.pair,A.free L hL,A.smoothing,hx.bound,
    A.large.eventually (eventually_ge_atTop (2*L))] with n hs hp hf hm hx' hr
  obtain ⟨u,hu,hg,hq⟩ := hf
  obtain ⟨h1,h2,h3⟩ := short_time hL hr hs.1 hs.2.1 hs.2.2
  let k := A.r n / L
  let j := A.r n - k
  have hj : A.r n ≤ 2*j := by unfold j k; omega
  have hk : A.r n = j+k := by unfold j k; omega
  have hb := tail_bound (by exact_mod_cast (show 0 < L by omega) : 0 < (L:ℝ))
    A.ha A.hc A.hg hs.1 h2 h3 hp.1 hp.2.1 (H.cut L) hp.2.2 hu hg (hq k)
  obtain ⟨hj1,hj2⟩ := hm j hj
  have hz := H.right hj1 (A.P n ^ k * H.Q L)
  unfold word
  rw [hk, pow_add, mul_assoc (X n), mul_assoc]
  refine (H.leftBound hz _).trans ((mul_le_of_le_one_left (H.pos _) hx').trans
    ((H.rightBound hj1 _).trans ?_))
  rw [mul_div_assoc]
  exact mul_le_mul hj2 hb (norm_nonneg _) A.hM


omit [Nontrivial E] in
theorem finite_head {X : ℕ → Op} (hx : Mark X) (L : ℕ) :
    Tendsto (fun n => ∑ i ∈ Finset.range (H.count L),
      ‖word A X n (H.e i) - A.K (H.e i)‖) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun n => ‖word A X n (H.e i) - A.K (H.e i)‖)
      atTop (𝓝 0) := by
    have hg := column (A.test i) (A.pair.mono fun _ hn => hn.1)
    have hu := (tendsto_iff_norm_sub_tendsto_zero.mp hg).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hx.strong (A.K (H.e i))))
    rw [zero_add] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [hx.bound] with n hn
    refine (triangle _ (X n (A.K (H.e i))) _).trans (add_le_add ?_ le_rfl)
    rw [word, mul_apply_eq_comp, ← map_sub]
    exact contraction hn _
  simpa using tendsto_finsetSum (Finset.range (H.count L)) (fun i _ => h i)

/-- Conditional operator form of Theorem S38.5 with a left factor
that is eventually contractive and tends strongly to the identity. -/
theorem hilbert_schmidt {X : ℕ → Op} (hx : Mark X) :
    Tendsto (fun n => H.size (word A X n - A.K)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : 0 < ε/3 := by positivity
  have hz : Tendsto (fun L : ℕ => A.M * (A.c * A.b + 2/(A.g*A.a)) / L)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨L,hL,ht,hk⟩ := ((eventually_ge_atTop 2).and
    ((hz.eventually (gt_mem_nhds hs)).and
      ((H.vanish A.heat).eventually (gt_mem_nhds hs)))).exists
  filter_upwards [long_class A hx, long_tail A hx L hL,
    (finite_head A hx L).eventually (gt_mem_nhds hs)] with n h1 h2 h3
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (H.pos _)]
  exact lt_of_le_of_lt (H.split h1.1 A.heat L) (by linarith only [h2,h3,ht,hk])

theorem identity_mark : Mark (fun _ => (1 : Op)) where
  bound := Eventually.of_forall fun _ => le_of_eq norm_one
  strong x := by simp

/-- The unmarked long product in (S38.15). -/
theorem block :
    Tendsto (fun n => H.size (A.P n ^ A.r n - A.K)) atTop (𝓝 0) := by
  simpa [word] using hilbert_schmidt A identity_mark

/-- Trace convergence for two arcs with an optional mark at their join. -/
theorem two_arcs (B : Arc H) {X : ℕ → Op} (hx : Mark X) :
    Tendsto (fun n => H.form (A.P n ^ A.r n) (word B X n))
      atTop (𝓝 (H.form A.K B.K)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := ((block A).mul_const B.M).add
    ((hilbert_schmidt B hx).const_mul (H.size A.K))
  simp only [zero_mul,mul_zero,zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [A.smoothing,long_class B hx] with n ha hb
  have hs := (ha (A.r n) (by omega)).1
  refine (triangle _ (H.form A.K (word B X n)) _).trans (add_le_add ?_ ?_)
  · rw [← H.subL hs A.heat hb.1]
    exact (H.schwarz (H.closedSub hs A.heat) hb.1).trans
      (mul_le_mul_of_nonneg_left hb.2 (H.pos _))
  · rw [← H.subR A.heat hb.1 B.heat]
    exact H.schwarz A.heat (H.closedSub hb.1 B.heat)

/-- Assume the two finite trace identities eventually. Apply the two-arc
limit to F and G for the denominator. In the paper these are the free arcs. -/
theorem midpoint (B F G : Arc H) {X Y : ℕ → Op} (hx : Mark X) (hy : Mark Y)
    {Z W : ℕ → ℂ}
    (hz : ∀ᶠ n in atTop, Z n = H.form (A.P n ^ A.r n) (word B X n))
    (hw : ∀ᶠ n in atTop, W n = H.form (F.P n ^ F.r n) (word G Y n))
    (h0 : H.form F.K G.K ≠ 0) :
    (∀ᶠ n in atTop, W n ≠ 0) ∧
    Tendsto (fun n => Z n / W n) atTop (𝓝 (H.form A.K B.K / H.form F.K G.K)) := by
  have hn : Tendsto Z atTop (𝓝 (H.form A.K B.K)) := (two_arcs A B hx).congr' (hz.mono fun _ h => h.symm)
  have hd : Tendsto W atTop (𝓝 (H.form F.K G.K)) := (two_arcs F G hy).congr' (hw.mono fun _ h => h.symm)
  exact ⟨hd.eventually (eventually_ne_nhds h0),hn.div hd h0⟩


/- A free step between two phase factors. Only convergence on fixed vectors
is needed, even though the argument of T depends on n. -/
omit [Nontrivial E] in
theorem conjugated {T U V : ℕ → Op} (hT : Mark T)
    (hu : ∀ᶠ n in atTop, ‖U n‖ ≤ 1) (hv : ∀ᶠ n in atTop, ‖V n‖ ≤ 1)
    (hi : ∀ᶠ n in atTop, ∀ x, U n (V n x) = x)
    (hc : ∀ x, ∃ y, Tendsto (fun n => V n x) atTop (𝓝 y)) :
    Mark (fun n => U n * T n * V n) where
  bound := by
    filter_upwards [hu,hT.bound,hv] with n h1 h2 h3
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h3).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans h1)))
  strong x := by
    obtain ⟨y,hy⟩ := hc x
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hy
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hT.strong y)
    have h := (h1.add h2).add h1
    simp only [zero_add] at h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [hu,hT.bound,hi] with n hn ht hi'
    simp only [mul_apply_eq_comp]
    have he : ‖U n (T n (V n x)) - x‖ ≤ ‖T n (V n x) - V n x‖ := by
      simpa only [map_sub, hi'] using contraction hn (T n (V n x) - V n x)
    apply he.trans
    refine (triangle _ y _).trans (add_le_add ?_ (le_of_eq (norm_sub_rev _ _)))
    refine (triangle _ (T n y) y).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact contraction ht _

omit [Nontrivial E] in
theorem mark_product {X Y : ℕ → Op} (hx : Mark X) (hy : Mark Y) :
    Mark (fun n => X n * Y n) where
  bound := by
    filter_upwards [hx.bound,hy.bound] with n h g
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) g).trans h)
  strong x := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hy.strong x)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hx.strong x))
    rw [zero_add] at h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [hx.bound] with n hn
    refine (triangle _ (X n x) _).trans (add_le_add ?_ le_rfl)
    rw [mul_apply_eq_comp, ← map_sub]
    exact contraction hn _

/-- When even n = true there are no spare steps. Otherwise apply the pair L n * R n. -/
def atJoin (even : ℕ → Bool) (L R : ℕ → Op) (n : ℕ) : Op :=
  if even n then 1 else L n * R n

theorem either_parity {L R : ℕ → Op} (even : ℕ → Bool) (hl : Mark L) (hr : Mark R) :
    Mark (atJoin even L R) where
  bound := by
    filter_upwards [(mark_product hl hr).bound] with n hn
    unfold atJoin
    split
    · exact le_of_eq norm_one
    · exact hn
  strong x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((mark_product hl hr).strong x) ε hε] with n hn
    unfold atJoin
    split
    · simpa using hε
    · exact hn


/-- Both factors are eventually contractive, with U ∘ V = id eventually.
The inner factor V converges on each fixed vector. -/
structure Gauge (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  U : ℕ → (E →L[ℂ] E)
  V : ℕ → (E →L[ℂ] E)
  outer : ∀ᶠ n in atTop, ‖U n‖ ≤ 1
  inner : ∀ᶠ n in atTop, ‖V n‖ ≤ 1
  inverse : ∀ᶠ n in atTop, ∀ x, U n (V n x) = x
  limit : ∀ x, ∃ y, Tendsto (fun n => V n x) atTop (𝓝 y)

def spare (T : ℕ → Op) (G : Gauge E) (n : ℕ) := G.U n * T n * G.V n

theorem join_limit {T : ℕ → Op} (ht : Mark T) (L R : Gauge E) (even : ℕ → Bool) :
    Mark (atJoin even (spare T L) (spare T R)) :=
  either_parity even (conjugated ht L.outer L.inner L.inverse L.limit)
    (conjugated ht R.outer R.inner R.inverse R.limit)

/-- The spare steps of both traces share the free step T. The four arcs
here are independent data. The parity flag refers to the separation of
the marks and can change with n. -/
theorem walk_limit (B F G : Arc H) {T : ℕ → Op} (ht : Mark T)
    (L R : Gauge E) (even : ℕ → Bool) {Z W : ℕ → ℂ}
    (hz : ∀ᶠ n in atTop, Z n = H.form (A.P n ^ A.r n)
      (word B (atJoin even (spare T L) (spare T R)) n))
    (hw : ∀ᶠ n in atTop, W n = H.form (F.P n ^ F.r n)
      (word G (atJoin even T T) n))
    (h0 : H.form F.K G.K ≠ 0) :
    (∀ᶠ n in atTop, W n ≠ 0) ∧
    Tendsto (fun n => Z n / W n) atTop (𝓝 (H.form A.K B.K / H.form F.K G.K)) :=
  midpoint A B F G (join_limit ht L R even) (either_parity even ht ht) hz hw h0

end

/-! ## A separate limit at fixed angle

For even N, fixed 0 < β < π and fixed h ≠ 0, §S38.14 gives return mass
at least one and a phase overlap uniformly below one on the longer arc. -/

section Fixed
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Op" => E →L[ℂ] E
variable {T J D : E →L[ℂ] E} {γ q : ℝ}

/-- In the spherical model J averages over the sphere. The estimate uses
the isometry of D and the bound ‖JDJ‖ ≤ q on the constant harmonic. -/
theorem separation (hj : ‖J‖ ≤ 1) (hd : ∀ x : E, ‖D x‖ = ‖x‖)
    (hov : ∀ x : E, ‖J (D (J x))‖ ≤ q * ‖x‖) (x : E) :
    (1-q)*‖x‖ ≤ ‖x-J x‖ + ‖D x-J (D x)‖ := by
  have h := contraction hj (D (x-J x))
  rw [hd, map_sub, map_sub] at h
  have h₁ : ‖D x‖ ≤ ‖D x-J (D x)‖ + ‖J (D x)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (D x-J (D x)) (J (D x))
  have h₂ : ‖J (D x)‖ ≤ ‖J (D x)-J (D (J x))‖ + ‖J (D (J x))‖ := by
    simpa only [sub_add_cancel] using norm_add_le (J (D x)-J (D (J x))) (J (D (J x)))
  rw [hd] at h₁
  linarith [hov x]

/-- The two-step contraction bound is uniform for common γ > 0 and q < 1. -/
theorem fixed_pair (hγ : 0 < γ) (hq : q < 1)
    (ht : ‖T‖ ≤ 1) (hj : ‖J‖ ≤ 1) (hc : ∀ x : E, T (J x) = J (T x))
    (gap : ∀ x : E, ‖T x‖^2 + γ*‖x-J x‖^2 ≤ ‖x‖^2)
    (hd : ∀ x : E, ‖D x‖ = ‖x‖) (hov : ∀ x : E, ‖J (D (J x))‖ ≤ q*‖x‖) :
    ‖T * D * T‖ ≤ Real.sqrt (1/(1+γ*(1-q)^2/2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  simp only [mul_apply_eq_comp]
  let v := T x
  have h₀ : ‖v-J v‖ ≤ ‖x-J x‖ := by
    simpa only [map_sub, hc, v] using contraction ht (x-J x)
  have ha := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  have hb := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hq.le) (norm_nonneg _))
    (separation hj hd hov v) 2
  have hc' : (1-q)^2*‖v‖^2/2 ≤ ‖x-J x‖^2 + ‖D v-J (D v)‖^2 := by
    linarith [sq_nonneg (‖v-J v‖ - ‖D v-J (D v)‖)]
  have hs := gap (D v)
  rw [hd] at hs
  have hg : ‖v‖^2 + γ*‖x-J x‖^2 ≤ ‖x‖^2 := gap x
  have hv := pow_le_pow_left₀ (norm_nonneg _) (contraction ht (D v)) 2
  rw [hd] at hv
  have loss : ‖T (D v)‖^2 * (1+γ*(1-q)^2/2) ≤ ‖x‖^2 := by
    linarith [mul_le_mul_of_nonneg_left hc' hγ.le,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ γ*(1-q)^2/2 by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ (by positivity)).mpr loss

/-- The normalized trace tends to zero under the stated gap, overlap,
factorization and norm bounds. A varying phase must obey a common overlap
bound q < 1, as in the fixed-angle argument in §S38.14. -/
theorem fixed_angle [Nontrivial E] (H : Calculus E) (hγ : 0 < γ) (hq : q < 1)
    (ht : ‖T‖ ≤ 1) (hj : ‖J‖ ≤ 1) (hc : ∀ x, T (J x) = J (T x))
    (gap : ∀ x, ‖T x‖^2 + γ*‖x-J x‖^2 ≤ ‖x‖^2)
    {phase P B C : ℕ → Op} {k : ℕ → ℕ} {M : ℝ} {Z W : ℕ → ℂ}
    (hk : Tendsto k atTop atTop)
    (data : ∀ᶠ n in atTop, (∀ x, ‖phase n x‖ = ‖x‖) ∧
      (∀ x, ‖J (phase n (J x))‖ ≤ q*‖x‖) ∧ ‖P n‖ ≤ ‖T * phase n * T‖ ∧
      H.S (B n) ∧ H.S (C n) ∧ H.size (B n) ≤ M ∧ H.size (C n) ≤ M ∧
      Z n = H.form (P n ^ k n * B n) (C n) ∧ 1 ≤ ‖W n‖) :
    Tendsto (fun n => Z n / W n) atTop (𝓝 0) := by
  let u := Real.sqrt (1/(1+γ*(1-q)^2/2))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : u < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    have hp : 0 < 1-q := sub_pos.mpr hq
    rw [one_pow]
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto (fun n => u ^ k n * M * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hu hu').comp hk).mul_const M).mul_const M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [data] with n hn
  obtain ⟨hd,ho,hp,hb,he,mb,me,hz,hw⟩ := hn
  have hpow : ‖P n ^ k n‖ ≤ u ^ k n :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
      (hp.trans (fixed_pair hγ hq ht hj hc gap hd ho)) _)
  rw [norm_div, hz]
  refine (div_le_self (norm_nonneg _) hw).trans ?_
  refine (H.schwarz (H.left hb _) he).trans ?_
  have hm : 0 ≤ M := (H.pos _).trans mb
  have hle := (H.leftBound hb (P n ^ k n)).trans
    (mul_le_mul hpow mb (H.pos _) (pow_nonneg hu _))
  exact mul_le_mul hle me (H.pos _) (mul_nonneg (pow_nonneg hu _) hm)

end
end Fixed

end Pendulum
