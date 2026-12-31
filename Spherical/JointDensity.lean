module

public import Spherical.PathSpace

/-!
# Product observables on finite paths

Products of single-site factors form a multiplicative family. Its
complex span is a unital algebra closed under conjugation. Two different
paths differ at some vertex, so even the single-site functions separate
points. Stone–Weierstrass gives uniform density on the whole path space.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical

def jointProduct {N : ℕ} (f : Fin N → C(Point,ℂ)) : C(Polygon N,ℂ) :=
  ⟨fun X => ∏ i, f i (X i), by fun_prop⟩

theorem jointProduct_apply {N : ℕ} (f : Fin N → C(Point,ℂ)) (X : Polygon N) :
    jointProduct f X = ∏ i, f i (X i) := rfl

theorem jointProduct_one (N : ℕ) : jointProduct (fun _ : Fin N => 1) = 1 := by
  ext X : 1
  simp [jointProduct_apply]

theorem jointProduct_mul {N : ℕ} (f g : Fin N → C(Point,ℂ)) :
    jointProduct f * jointProduct g = jointProduct (fun i => f i * g i) := by
  ext X : 1
  simp [jointProduct_apply, Finset.prod_mul_distrib]

theorem jointProduct_star {N : ℕ} (f : Fin N → C(Point,ℂ)) :
    star (jointProduct f) = jointProduct (fun i => star (f i)) := by
  ext X : 1
  change star (∏ i, f i (X i)) = ∏ i, star (f i (X i))
  rw [star_prod]

theorem vertexProduct_ofFn {N : ℕ} (f : Fin N → Weight) (X : ℕ → Point) (k : ℕ) :
    vertexProduct (List.ofFn f) X k = ∏ i, f i (X (k + i.val)) := by
  induction N generalizing k with
  | zero => simp [vertexProduct]
  | succ n ih =>
    rw [List.ofFn_succ, vertexProduct, ih, Fin.prod_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show k + 1 + i.val = k + (i.val + 1) by omega]

theorem jointProduct_prefix {N : ℕ} (f : Fin N → C(Point,ℂ)) (X : ℕ → Point) :
    jointProduct f (prefixPath N X) = vertexProduct (List.ofFn fun i => Weight.ofC (f i)) X 0 := by
  rw [vertexProduct_ofFn]
  simp only [Nat.zero_add]
  rfl

private abbrev spanProducts (N : ℕ) :=
  Submodule.span ℂ (Set.range (jointProduct (N := N)))

private theorem in_span {N : ℕ} (f : Fin N → C(Point,ℂ)) : jointProduct f ∈ spanProducts N :=
  Submodule.subset_span (Set.mem_range_self f)

private theorem one_in_span (N : ℕ) : (1 : C(Polygon N,ℂ)) ∈ spanProducts N :=
  jointProduct_one N ▸ in_span (fun _ : Fin N => 1)

private theorem mul_in_span {N : ℕ} {a b : C(Polygon N,ℂ)}
    (ha : a ∈ spanProducts N) (hb : b ∈ spanProducts N) :
    a * b ∈ spanProducts N := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g,rfl⟩ := hb
      rw [jointProduct_mul]
      exact in_span _
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact (spanProducts N).add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact (spanProducts N).smul_mem _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (spanProducts N).add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact (spanProducts N).smul_mem _ hx

private def products (N : ℕ) : StarSubalgebra ℂ C(Polygon N,ℂ) where
  carrier := ↑(spanProducts N)
  mul_mem' := mul_in_span
  one_mem' := one_in_span N
  add_mem' := (spanProducts N).add_mem
  zero_mem' := (spanProducts N).zero_mem
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (spanProducts N).smul_mem a (one_in_span N)
  star_mem' := by
    intro a ha
    change a ∈ spanProducts N at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f,rfl⟩ := ha
      rw [jointProduct_star]
      exact in_span _
    | zero => rw [star_zero]; exact (spanProducts N).zero_mem
    | add x y _ _ hx hy => rw [star_add]; exact (spanProducts N).add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact (spanProducts N).smul_mem _ hx

private theorem products_sep (N : ℕ) : (products N).SeparatesPoints := by
  intro X Y h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  obtain ⟨f,hf⟩ : ∃ f : C(Point,ℂ), f (X k) ≠ f (Y k) := by
    by_cases hw : horizontal (X k) = horizontal (Y k)
    · exact ⟨Zfun, fun e => hk (point_ext (Complex.ofReal_injective e) hw)⟩
    · exact ⟨Wfun,hw⟩
  let g : Fin N → C(Point,ℂ) := fun i => if k = i then f else 1
  have he (U : Polygon N) : jointProduct g U = f (U k) := by
    change (∏ i, g i (U i)) = _
    have hj (i : Fin N) : g i (U i) = if k = i then f (U i) else 1 := by
      unfold g
      split <;> rfl
    simp only [hj, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  exact ⟨jointProduct g, ⟨_,in_span g,rfl⟩, by rw [he, he]; exact hf⟩

theorem dense_jointProducts (N : ℕ) :
    Dense (Submodule.span ℂ (Set.range (jointProduct (N := N))) : Set C(Polygon N,ℂ)) := by
  intro f
  change f ∈ (products N).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (products_sep N)]
  trivial

end Pendulum.Spherical
