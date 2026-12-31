module

public import Spherical.Density
public import Spherical.GeoTurn
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Passage from continuous harmonics to the full probability L² space
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

abbrev SphereL2 := Lp ℂ 2 uniform
abbrev includeC : C(Point,ℂ) →L[ℂ] SphereL2 := ContinuousMap.toLp 2 uniform ℂ

theorem includeC_ae (f : C(Point,ℂ)) : ⇑(includeC f) =ᵐ[uniform] ⇑f :=
  ContinuousMap.coeFn_toLp uniform f

theorem includeC_inner (f g : C(Point,ℂ)) :
    ⟪includeC f, includeC g⟫_ℂ = ∫ x, conj (f x) * g x ∂uniform := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeC_ae f, includeC_ae g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]

theorem includeC_dense : DenseRange includeC :=
  ContinuousMap.toLp_denseRange ℂ uniform ℂ (by simp)

theorem modes_total :
    ⊤ ≤ (Submodule.span ℂ (Set.range (includeC ∘ mode))).topologicalClosure := by
  have hd := includeC_dense.dense_image includeC.continuous dense_modes
  rw [Set.range_comp]
  change ⊤ ≤ (Submodule.span ℂ (includeC.toLinearMap '' Set.range mode)).topologicalClosure
  rw [← Submodule.map_span]
  intro v _
  exact hd v

theorem mode_separates (f : C(Point,ℂ))
    (h : ∀ i, (∫ x, conj (mode i x) * f x ∂uniform) = 0) : f = 0 := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) uniform
  rw [map_zero]
  have ht := Submodule.topologicalClosure_eq_top_iff.mp (top_unique modes_total)
  have hmem : includeC f ∈ (Submodule.span ℂ (Set.range (includeC ∘ mode)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      rw [inner_eq_zero_symm, Function.comp_apply, includeC_inner, h]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  rwa [ht, Submodule.mem_bot] at hmem

theorem mode_turn (u : Circle) (i : ℕ) (x : Point) :
    mode i (turn u x) = (u:ℂ)^i.sqrt * conj (u:ℂ)^slot i * mode i x := by
  simp only [mode_apply, harmonic_eq, height_turn, horizontal_turn,
    raw_rotate _ _ _ _ _ (unit_circle_mul u), mul_div_assoc]

theorem mode_slot_orthogonal (i j : ℕ) (h : i ≠ j) (hd : i.sqrt = j.sqrt) :
    (∫ x, conj (mode i x) * mode j x ∂uniform) = 0 := by
  have hn : slot i ≠ slot j := by
    have hi := Nat.sqrt_le i
    have hj := Nat.sqrt_le j
    rw [hd] at hi
    unfold slot
    rw [hd]
    omega
  obtain ⟨u,hu⟩ := separate_power hn
  let I := ∫ x, conj (mode i x) * mode j x ∂uniform
  have hrot : (u:ℂ)^slot i * I = (u:ℂ)^slot j * I := by
    conv_rhs =>
      unfold I
      rw [← uniform_turn u _ (by fun_prop)]
    unfold I
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mode_turn, mode_turn, map_mul, map_mul, map_pow, map_pow, starRingEnd_self_apply, hd]
    have he (n : ℕ) : (u:ℂ)^n * conj (u:ℂ)^n = 1 := by rw [← mul_pow, unit_circle_mul, one_pow]
    calc
      _ = ((u:ℂ)^j.sqrt * conj (u:ℂ)^j.sqrt) * ((u:ℂ)^slot j * conj (u:ℂ)^slot j) *
          ((u:ℂ)^slot i * (conj (mode i x) * mode j x)) := by rw [he, he, one_mul, one_mul]
      _ = _ := by ring
  exact (mul_eq_zero.mp (by rw [sub_mul, hrot, sub_self] :
    ((u:ℂ)^slot i - (u:ℂ)^slot j) * I = 0)).resolve_left (sub_ne_zero.mpr hu)

end Pendulum.Spherical
