module

public import Spherical.Function

/-!
# Completeness on the sphere

The extremal modes give all pure powers of the two horizontal coordinates
w and w̄. Their product is 1 − z². The height recurrence therefore puts
every coordinate polynomial in the finite span, and Stone–Weierstrass
gives uniform density before any passage to L².
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped ComplexConjugate

private abbrev S := Submodule.span ℂ (Set.range mode)

private lemma mode_mem (i : ℕ) : mode i ∈ S :=
  Submodule.subset_span (Set.mem_range_self i)

private lemma height_mem {f : C(Point,ℂ)} (hf : f ∈ S) : Zfun * f ∈ S := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    by_cases h : ∃ k, up k = i
    · obtain ⟨k, rfl⟩ := h
      rw [mode_height_up]
      exact S.add_mem (S.smul_mem _ (mode_mem _)) (S.smul_mem _ (mode_mem _))
    · rw [mode_height_edge i h]
      exact S.smul_mem _ (mode_mem _)
  | zero => rw [mul_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact S.smul_mem _ hx

private lemma extremes (l : ℕ) : Wfun^l ∈ S ∧ (star Wfun)^l ∈ S := by
  have raw_mem (j : ℕ) (hj : j ≤ l+l) (f : C(Point,ℂ))
      (h : ∀ x, f x = raw l j (height x) (horizontal x)) : f ∈ S := by
    have e : f = (rawNorm l j : ℂ) • mode (l*l+j) := by
      ext x : 1
      rw [smul_apply, mode_index l j hj, smul_eq_mul, h, mul_div_cancel₀]
      exact_mod_cast (rawNorm_pos l j).ne'
    rw [e]
    exact S.smul_mem _ (mode_mem _)
  constructor
  · apply raw_mem 0 (by omega)
    intro x
    rw [raw_bottom, pow_apply]
    rfl
  · have h : (-star Wfun)^l ∈ S := by
      apply raw_mem (2*l) (by omega)
      intro x
      rw [raw_top, pow_apply]
      rfl
    have e : (star Wfun)^l = ((-1:ℂ)^l) • (-star Wfun)^l := by
      ext x : 1
      simp only [smul_apply, pow_apply, neg_apply,
        smul_eq_mul, ← mul_pow, neg_mul, one_mul, neg_neg]
    rw [e]
    exact S.smul_mem _ h

private lemma mixed (b c : ℕ) : Wfun^b * (star Wfun)^c ∈ S := by
  induction b generalizing c with
  | zero => simpa using (extremes c).2
  | succ b ih =>
    cases c with
    | zero => simpa using (extremes (b+1)).1
    | succ c =>
      have e : Wfun * star Wfun = 1 - Zfun^2 := by
        ext x : 1
        exact eq_sub_of_add_eq' (point_eq x)
      rw [pow_succ, pow_succ, mul_mul_mul_comm, e, mul_sub, mul_one, sq,
        mul_comm _ (Zfun * Zfun), mul_assoc]
      exact S.sub_mem (ih c) (height_mem (height_mem (ih c)))

private def good (f : C(Point,ℂ)) : Prop := ∀ b c : ℕ, f * (Wfun^b * star Wfun^c) ∈ S
private def preserves (f : C(Point,ℂ)) : Prop := ∀ g, good g → good (f * g)

private def coords : StarSubalgebra ℂ C(Point,ℂ) where
  carrier := {f | preserves f ∧ preserves (star f)}
  zero_mem' := by
    have h : preserves 0 := fun g _ b c => by simp
    exact ⟨h, by rwa [star_zero]⟩
  add_mem' := by
    have add {f g} (hf : preserves f) (hg : preserves g) : preserves (f+g) := by
      intro u hu b c
      rw [add_mul, add_mul]
      exact S.add_mem (hf u hu b c) (hg u hu b c)
    exact fun {f g} hf hg => ⟨add hf.1 hg.1, by rw [star_add]; exact add hf.2 hg.2⟩
  one_mem' := by
    have h : preserves 1 := fun g hg => by rwa [one_mul]
    exact ⟨h, by rwa [star_one]⟩
  mul_mem' := by
    have mul {f g} (hf : preserves f) (hg : preserves g) : preserves (f*g) := by
      intro u hu
      rw [mul_assoc]
      exact hf _ (hg _ hu)
    exact fun {f g} hf hg => ⟨mul hf.1 hg.1, by rw [star_mul]; exact mul hg.2 hf.2⟩
  algebraMap_mem' := by
    have h (a : ℂ) : preserves (algebraMap ℂ C(Point,ℂ) a) := by
      intro u hu b c
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
      exact S.smul_mem _ (hu b c)
    exact fun r => ⟨h r, by simpa only [Algebra.algebraMap_eq_smul_one, star_smul, star_one] using h (star r)⟩
  star_mem' := fun {f} hf => ⟨hf.2, by rw [star_star]; exact hf.1⟩

private lemma coords_sep : coords.SeparatesPoints := by
  have hz : Zfun ∈ coords := by
    have h : preserves Zfun := by
      intro g hg b c
      rw [mul_assoc]
      exact height_mem (hg b c)
    have e : star Zfun = Zfun := by ext x : 1; simp [Zfun]
    exact ⟨h, by rwa [e]⟩
  have hw : Wfun ∈ coords := by
    constructor
    · intro g hg b c
      convert hg (b+1) c using 1
      rw [pow_succ]
      ring
    · intro g hg b c
      convert hg b (c+1) using 1
      rw [pow_succ]
      ring
  intro x y ne
  by_cases h : horizontal x = horizontal y
  · exact ⟨Zfun, ⟨Zfun,hz,rfl⟩, fun e => ne (point_ext (Complex.ofReal_injective e) h)⟩
  · exact ⟨Wfun, ⟨Wfun,hw,rfl⟩, h⟩

set_option maxHeartbeats 600000 in
theorem dense_modes : Dense (Submodule.span ℂ (Set.range mode) : Set C(Point,ℂ)) := by
  have hsub : (coords : Set C(Point,ℂ)) ⊆ S := by
    intro f hf
    have h₁ : good 1 := fun b c => by rw [one_mul]; exact mixed b c
    have h : preserves f := hf.1
    simpa using h 1 h₁ 0 0
  intro f
  apply closure_mono hsub
  change f ∈ coords.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ coords_sep]
  trivial

end Pendulum.Spherical
