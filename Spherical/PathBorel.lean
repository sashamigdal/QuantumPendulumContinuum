module

public import Spherical.PathMeasure

/-!
# Bounded Borel products under the closed path measure

Moving one vertex to the front reduces the approximation error to a
single uniform spherical integral. At six steps we can still move
the bounded multiplier past a trace-class product containing all
the steps. Then move the diagonal step without changing any diagonal
entry. Approximate the vertex factors one at a time in L¹.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

private theorem step_trace_rotate (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (A : Op) :
    diagonalTrace (fullStep β * A) = diagonalTrace (A * fullStep β) := by
  apply tsum_congr
  intro i
  have he : fullStep β (basis i) = (p i.sqrt β : ℂ) • basis i := by
    apply lp.ext
    funext j
    change fullStep β (basis i) j = (p i.sqrt β : ℂ) * basis i j
    rw [fullStep_apply _ hb]
    by_cases h : j = i
    · rw [h]
    · rw [basis, lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]
  rw [basis_inner, basis_inner]
  change fullStep β (A (basis i)) i = A (fullStep β (basis i)) i
  rw [he, map_smul, fullStep_apply _ hb]
  rfl

theorem closedWalk_rotate (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length) (k : ℕ) :
    closedWalk β (L.rotate k) = closedWalk β L := by
  induction k generalizing L with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
    cases L with
    | nil => simp at hn
    | cons w L =>
      have hc := matrixWord_class β hb ((1 : Op) :: L.map Weight.matrix) (by simpa using hn)
      rw [matrixWord, one_mul] at hc
      rw [List.rotate_cons_succ, ih _ (by simpa [List.length_cons] using hn),
        closedWalk_trace _ hb _ (by simpa [List.length_cons] using hn), closedWalk_trace _ hb _ hn]
      simp only [walkMatrix, List.map_append, List.map_cons, List.map_nil, matrixWord_append,
        matrixWord, mul_one]
      rw [mul_assoc w.matrix (fullStep β) _, hc.cyclic, mul_assoc (fullStep β),
        step_trace_rotate β hb, mul_assoc]

private abbrev bare (n : ℕ) : List Weight := List.replicate n (Weight.ofC 1)

private theorem bare_act (β : ℝ) (n : ℕ) (g : Frame) (f : Point → ℂ) (x : Point) :
    walkFun β (bare n) f (act g x) =
      walkFun β (bare n) (fun y => f (act g y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [bare, List.replicate_succ, walkFun, avgFun_act]
    change (1:ℂ) * _ = (1:ℂ) * _
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    exact ih _

private theorem bare_const (β : ℝ) (n : ℕ) (s : ℝ) (hs : 0 < s) (x : Point) :
    walkFun β (bare n) (fun y => returnKernel s (x,y)) x =
      walkIntegral β (bare n) (returnKernel s) := by
  have he (z : Point) : walkFun β (bare n) (fun y => returnKernel s (z,y)) z =
      walkFun β (bare n) (fun y => returnKernel s (x,y)) x := by
    rw [← swapFrame_left x z]
    rw [bare_act]
    simp_rw [returnKernel_act s hs]
  unfold walkIntegral
  simp_rw [he]
  simp

private theorem weight_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (w : Weight) (u : X → Point) (hu : Measurable u) :
    Integrable (fun x => w (u x)) μ :=
  Integrable.of_bound (w.measurable.comp hu).aestronglyMeasurable w.supNorm
    (.of_forall fun _ => w.norm_le_supNorm _)

private theorem cons_diff (β : ℝ) (L : List Weight) (w v : Weight) (s : ℝ) (hs : 0 < s) :
    ‖walkIntegral β (w :: L) (returnKernel s) - walkIntegral β (v :: L) (returnKernel s)‖ ≤
      (∫ x, ‖w x - v x‖ ∂uniform) * ((L.map Weight.supNorm).prod *
        (walkIntegral β (bare (L.length+1)) (returnKernel s)).re) := by
  let M := (L.map Weight.supNorm).prod * (walkIntegral β (bare (L.length+1)) (returnKernel s)).re
  have hd : Integrable (fun x => ‖w x - v x‖) uniform :=
    ((weight_integrable uniform w id measurable_id).sub
      (weight_integrable uniform v id measurable_id)).norm
  change _ ≤ _ * M
  rw [walkIntegral, walkIntegral,
    ← integral_sub (walk_diagonal_integrable _ _ _) (walk_diagonal_integrable _ _ _),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hd.mul_const M)
  filter_upwards with x
  rw [walkFun, walkFun, ← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := walkFun_dom β (Weight.ofC 1 :: L)
    ⟨fun y => returnKernel s (x,y), by fun_prop⟩ (returnKernel_norm s hs x) x
  rw [List.length_cons, List.map_cons, List.prod_cons, Weight.supNorm_one, one_mul,
    walkFun] at h
  change ‖(1:ℂ) * avgFun β (walkFun β L (fun y => returnKernel s (x,y))) x‖ ≤
    _ * (walkFun β (bare (L.length+1)) (fun y => returnKernel s (x,y)) x).re at h
  rw [one_mul, bare_const β _ s hs] at h
  exact h

theorem closedWalk_cons_diff (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (L : List Weight) (hn : 6 ≤ L.length+1) (w v : Weight) :
    ‖closedWalk β (w :: L) - closedWalk β (v :: L)‖ ≤
      (∫ x, ‖w x - v x‖ ∂uniform) * ((L.map Weight.supNorm).prod *
        (closedWalk β (List.replicate (L.length+1) (Weight.ofC 1))).re) := by
  have lim (R : List Weight) (hr : 6 ≤ R.length) :
      Tendsto (fun s => walkIntegral β R (returnKernel s)) (𝓝[>] (0:ℝ)) (𝓝 (closedWalk β R)) := by
    rw [closedWalk_trace β hb R hr]
    exact closedWalk_limit β hb R hr
  exact le_of_tendsto_of_tendsto ((lim (w::L) hn).sub (lim (v::L) hn)).norm
    (((lim (bare (L.length+1)) (by simpa only [bare, List.length_replicate] using hn)).re.const_mul _).const_mul _)
    (eventually_mem_nhdsWithin.mono fun s hs => cons_diff β L w v s hs)

private theorem prod_bound {N : ℕ} (f : Fin N → Weight) (X : Polygon N) (S : Finset (Fin N)) :
    ‖∏ i ∈ S, f i (X i)‖ ≤ ∏ i ∈ S, (f i).supNorm := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, norm_mul]
    exact mul_le_mul ((f i).norm_le_supNorm _) ih (norm_nonneg _) (f i).supNorm_nonneg

theorem weightProduct_integrable {N : ℕ} (μ : Measure (Polygon N)) [IsFiniteMeasure μ]
    (f : Fin N → Weight) : Integrable (fun X => ∏ i, f i (X i)) μ := by
  have hm : Measurable (fun X : Polygon N => ∏ i, f i (X i)) :=
    Finset.measurable_prod _ (fun i _ => (f i).measurable.comp (measurable_pi_apply i))
  exact Integrable.of_bound hm.aestronglyMeasurable _
    (.of_forall fun X => prod_bound f X Finset.univ)

private theorem prod_update {N : ℕ} (f : Fin N → Weight) (i : Fin N) (w : Weight)
    (X : Polygon N) :
    (∏ j, Function.update f i w j (X j)) =
      w (X i) * ∏ j ∈ Finset.univ.erase i, f j (X j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem measure_diff (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (f : Fin N → Weight) (i : Fin N) (w : Weight) :
    ‖(∫ X, ∏ j, f j (X j) ∂closedPathMeasure β hb N hn) -
      (∫ X, ∏ j, Function.update f i w j (X j) ∂closedPathMeasure β hb N hn)‖ ≤
    (∫ x, ‖f i x - w x‖ ∂uniform) *
      ((closedPathMeasure β hb N hn).real Set.univ *
        ∏ j ∈ Finset.univ.erase i, (f j).supNorm) := by
  let μ := closedPathMeasure β hb N hn
  let A := ∏ j ∈ Finset.univ.erase i, (f j).supNorm
  let d := fun x => ‖f i x - w x‖
  have hi : Integrable (fun X : Polygon N => d (X i)) μ :=
    ((weight_integrable μ (f i) _ (measurable_pi_apply i)).sub
      (weight_integrable μ w _ (measurable_pi_apply i))).norm
  have hm : Measurable d := ((f i).measurable.sub w.measurable).norm
  have hu : (∫ X : Polygon N, d (X i) ∂μ) =
      μ.real Set.univ * (∫ x, d x ∂uniform) := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable,
      closedPathMeasure_marginal, integral_smul_measure]
    rfl
  rw [← integral_sub (weightProduct_integrable _ _) (weightProduct_integrable _ _)]
  refine (norm_integral_le_of_norm_le (hi.mul_const A) ?_).trans ?_
  · filter_upwards with X
    rw [prod_update, ← Finset.mul_prod_erase _ (fun j => f j (X j)) (Finset.mem_univ i),
      ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (prod_bound f X _) (norm_nonneg _)
  · rw [integral_mul_const, hu]
    change μ.real Set.univ * _ * A ≤ _ * (μ.real Set.univ * A)
    exact le_of_eq (by ring)


private theorem ofFn_update {N : ℕ} (f : Fin N → Weight) (i : Fin N) (w : Weight) :
    List.ofFn (Function.update f i w) = (List.ofFn f).set i.val w := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  split
  · next h => subst j; rw [Function.update_self]
  · next h => rw [Function.update_of_ne (by intro he; exact h (congrArg Fin.val he.symm))]

private def rest {N : ℕ} (f : Fin N → Weight) (i : Fin N) :=
  ((List.ofFn f).drop (i.val+1)) ++ ((List.ofFn f).take i.val)

private theorem rotate_updated {N : ℕ} (f : Fin N → Weight) (i : Fin N) (w : Weight) :
    (List.ofFn (Function.update f i w)).rotate i.val = w :: rest f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [ofFn_update, List.set_eq_take_cons_drop _ hi]
  have h := List.rotate_append_length_eq ((List.ofFn f).take i.val)
    (w :: (List.ofFn f).drop (i.val+1))
  rw [List.length_take, min_eq_left hi.le] at h
  exact h

private theorem rest_len {N : ℕ} (f : Fin N → Weight) (i : Fin N) :
    (rest f i).length + 1 = N := by
  have h := congrArg List.length (rotate_updated f i (f i))
  simpa only [List.length_rotate, List.length_ofFn, List.length_cons] using h.symm

private theorem rotated_diff (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)
    (f : Fin N → Weight) (i : Fin N) (w : Weight) :
    ‖closedWalk β (List.ofFn f) - closedWalk β (List.ofFn (Function.update f i w))‖ ≤
    (∫ x, ‖f i x - w x‖ ∂uniform) * (((rest f i).map Weight.supNorm).prod *
        (closedWalk β (List.replicate N (Weight.ofC 1))).re) := by
  have e := rotate_updated f i (f i)
  rw [Function.update_eq_self] at e
  rw [← closedWalk_rotate β hb (List.ofFn f) (by simpa) i.val, e,
    ← closedWalk_rotate β hb (List.ofFn (Function.update f i w)) (by simpa) i.val,
    rotate_updated]
  simpa only [rest_len] using closedWalk_cons_diff β hb (rest f i)
    (by rwa [rest_len]) (f i) w

private theorem approx_eq (w : Weight) (P Q : Weight → ℂ) (A B : ℝ)
    (hP : ∀ v, ‖P w - P v‖ ≤ (∫ x, ‖w x - v x‖ ∂uniform) * A)
    (hQ : ∀ v, ‖Q w - Q v‖ ≤ (∫ x, ‖w x - v x‖ ∂uniform) * B)
    (h : ∀ g : C(Point,ℂ), P (Weight.ofC g) = Q (Weight.ofC g)) :
    P w = Q w := by
  by_contra hne
  have he : 0 < dist (P w) (Q w) := dist_pos.mpr hne
  let D := |A| + |B| + 1
  have hd : 0 < D := by unfold D; positivity
  have hw : Integrable w.val uniform := weight_integrable uniform w id measurable_id
  obtain ⟨g,_,hg,hc,_⟩ := hw.exists_hasCompactSupport_integral_sub_le
    (ε := dist (P w) (Q w) / 2 / D) (by positivity)
  let v := Weight.ofC ⟨g,hc⟩
  let d := ∫ x, ‖w x - v x‖ ∂uniform
  have hp : P v = Q v := h _
  have hd' : d * D ≤ dist (P w) (Q w) / 2 := (le_div_iff₀ hd).mp hg
  have hle : A + B ≤ D := by unfold D; linarith [le_abs_self A, le_abs_self B]
  have hd0 : 0 ≤ d := integral_nonneg fun _ => norm_nonneg _
  have hh : dist (P w) (Q w) ≤ d * D := calc
    _ ≤ dist (P w) (P v) + dist (Q w) (P v) := dist_triangle_right _ _ _
    _ ≤ d * A + d * B := by
      refine add_le_add ?_ ?_
      · rw [dist_eq_norm]; exact hP v
      · rw [hp, dist_eq_norm]; exact hQ v
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle hd0
  linarith

/-- The measure and the trace agree for products of arbitrary bounded
Borel functions. The positivity of the total mass is unnecessary. -/
theorem closedPathMeasure_borel (β : ℝ) (hb : 0 < β ∧ β < Real.pi)
    (N : ℕ) (hn : 6 ≤ N) (f : Fin N → Weight) :
    (∫ X, ∏ i, f i (X i) ∂closedPathMeasure β hb N hn) = closedWalk β (List.ofFn f) := by
  suffices ∀ S : Finset (Fin N), (∀ i ∉ S, Continuous (f i).val) →
      (∫ X, ∏ i, f i (X i) ∂closedPathMeasure β hb N hn) = closedWalk β (List.ofFn f) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro hc
    let g : Fin N → C(Point,ℂ) := fun i => ⟨f i, hc i (by simp)⟩
    exact closedPathMeasure_product β hb N hn g
  | @insert i S hi ih =>
    intro hc
    let P := fun w : Weight =>
      ∫ X, ∏ j, Function.update f i w j (X j) ∂closedPathMeasure β hb N hn
    let Q := fun w : Weight => closedWalk β (List.ofFn (Function.update f i w))
    have he : P (f i) = Q (f i) := by
      apply approx_eq (f i) P Q _ _
      · intro v
        unfold P
        rw [Function.update_eq_self]
        exact measure_diff β hb N hn f i v
      · intro v
        unfold Q
        rw [Function.update_eq_self]
        exact rotated_diff β hb N hn f i v
      · intro g
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact g.continuous
        · rw [Function.update_of_ne hji]
          exact hc j (by simp [hji,hj])
    simpa only [P,Q,Function.update_eq_self] using he

end Pendulum.Spherical
