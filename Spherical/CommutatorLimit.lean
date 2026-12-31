module

public import Spherical.Commutator
import Mathlib.Tactic.Module

/-!
# Commutators on a fixed harmonic

After division by δ² the variation of the free step converges to the
diagonal generator on each harmonic. Cosine multiplication changes degree
by one in either direction. The two multiplications in the
second commutator leave the output in degrees l−2, l and l+2. The
diagonal terms combine by the identity between
the two neighboring Jacobi coefficients, yielding (1 − cos² θ)/2.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology ContinuousLinearMap

private def eigen (l : ℝ) : ℂ := -(l:ℂ) * (l+1:ℂ) / 4

private theorem p_residual_limit (l : ℕ) :
    Tendsto (fun δ => (↑((δ^2)⁻¹ : ℝ) : ℂ) * ((p l δ:ℂ) - 1))
      (𝓝[>] (0:ℝ)) (𝓝 (eigen l)) := by
  have hp : Tendsto (p l) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (p_tendsto l)
  have h₂ := (p_generator l).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hh := ((h₂.const_mul 2).div (hp.add_const 1) (by norm_num)).ofReal
  have he : (↑(2 * (-(l:ℝ) * (l+1) / 4) / (1 + 1)) : ℂ) = eigen l := by
    unfold eigen
    push_cast
    ring
  rw [neg_mul] at he
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually_const_le (by norm_num : (0:ℝ) < 1),
    self_mem_nhdsWithin] with δ hx hδ
  change 0 < δ at hδ
  have hn : 0 < p l δ + 1 := by linarith
  simp only [Pi.div_apply]
  norm_cast
  field_simp
  ring

/-- A scalar multiple of one harmonic, allowing zero at a missing neighbor. -/
private def Mode (v : Modes) (l : ℝ) : Prop :=
  v = 0 ∨ ∃ (i : ℕ) (c : ℂ), v = c • basis i ∧ (i.sqrt:ℝ) = l

private theorem mode_basis (i : ℕ) : Mode (basis i) (i.sqrt:ℝ) :=
  Or.inr ⟨i, 1, (one_smul _ _).symm, rfl⟩

private theorem Mode.upward {v : Modes} {l : ℝ} (h : Mode v l) : Mode (raise v) (l+1) := by
  rcases h with rfl | ⟨i,c,rfl,rfl⟩
  · exact Or.inl (map_zero _)
  · rw [map_smul, raise_basis, smul_smul]
    exact Or.inr ⟨_,_,rfl, by rw [up_sqrt, Nat.cast_succ]⟩

private theorem Mode.downward {v : Modes} {l : ℝ} (h : Mode v l) : Mode (lower v) (l-1) := by
  rcases h with rfl | ⟨i,c,rfl,rfl⟩
  · exact Or.inl (map_zero _)
  · by_cases he : ∃ j, up j = i
    · obtain ⟨j,rfl⟩ := he
      rw [map_smul, lower_basis_up, smul_smul]
      exact Or.inr ⟨_,_,rfl, by rw [up_sqrt, Nat.cast_succ]; ring⟩
    · exact Or.inl (by rw [map_smul, lower_basis_edge _ he, smul_zero])

private def residual (δ : ℝ) : Op := (((δ^2)⁻¹ : ℝ) : ℂ) • (step δ - 1)

private theorem Mode.residual_limit {v : Modes} {l : ℝ} (h : Mode v l) :
    Tendsto (fun δ => residual δ v) (𝓝[>] (0:ℝ)) (𝓝 (eigen l • v)) := by
  rcases h with rfl | ⟨i,c,rfl,rfl⟩
  · simp
  · refine ((p_residual_limit i.sqrt).smul_const (c • basis i)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const
      (by positivity : 0 < Real.pi/4)] with δ hδ hd
    change _ = (↑((δ^2)⁻¹ : ℝ):ℂ) • (step δ (c • basis i) - c • basis i)
    rw [map_smul, step_basis δ hδ hd]
    module

theorem raise_lower (i : ℕ) : raise (lower (basis i)) = (downSq i:ℂ) • basis i := by
  by_cases h : ∃ j, up j = i
  · obtain ⟨j,rfl⟩ := h
    rw [lower_basis_up, map_smul, raise_basis, downSq_up, Complex.ofReal_pow, smul_smul, sq]
  · rw [lower_basis_edge _ h, map_zero, downSq_edge _ h, Complex.ofReal_zero, zero_smul]

theorem lower_raise (i : ℕ) : lower (raise (basis i)) = ((coeff i:ℂ)^2) • basis i := by
  rw [raise_basis, map_smul, lower_basis_up, smul_smul, sq]

private def ncomm (δ : ℝ) : Op := latitude * residual δ - residual δ * latitude

private theorem ncomm_eq (δ : ℝ) :
    ncomm δ = (↑((δ^2)⁻¹ : ℝ):ℂ) • (latitude * step δ - step δ * latitude) := by
  rw [ncomm, residual, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    mul_sub, sub_mul, mul_one, one_mul]
  congr 1
  abel

private def vchange (v : Modes) (l : ℝ) : Modes :=
  latitude (eigen l • v) - (eigen (l-1) • lower v + eigen (l+1) • raise v)

private theorem Mode.ncomm_limit {v : Modes} {l : ℝ} (h : Mode v l) :
    Tendsto (fun δ => ncomm δ v) (𝓝[>] (0:ℝ)) (𝓝 (vchange v l)) := by
  have hh := ((latitude.continuous.continuousAt.tendsto.comp h.residual_limit).sub
    (h.downward.residual_limit.add h.upward.residual_limit))
  refine hh.congr' (Eventually.of_forall fun δ => ?_)
  change latitude (residual δ v) - (residual δ (lower v) + residual δ (raise v)) =
    latitude (residual δ v) - residual δ (latitude v)
  rw [← map_add]; rfl

private theorem potential_identity (i : ℕ) :
    latitude (vchange (basis i) i.sqrt) -
      (vchange (lower (basis i)) ((i.sqrt:ℝ)-1) + vchange (raise (basis i)) ((i.sqrt:ℝ)+1)) =
    ((1/2:ℂ) • (1-latitude^2 : Op)) (basis i) := by
  have ha : (2*(i.sqrt:ℂ)+3)*(coeff i:ℂ)^2 - (2*(i.sqrt:ℂ)-1)*(downSq i:ℂ) = 1 := by
    exact_mod_cast coeff_balance i
  simp only [vchange, latitude, eigen, sq, smul_apply, sub_apply, add_apply, mul_apply_eq_comp,
    map_smul, map_add, map_sub, lower_raise, raise_lower, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast]
  change _ = (1/2:ℂ) • (basis i - _)
  match_scalars <;> first | ring1 | linear_combination ha / 2

theorem latitude_second_limit (i : ℕ) :
    Tendsto (fun δ : ℝ => (((δ^2)⁻¹ : ℝ) : ℂ) •
      ((latitude * (latitude * step δ - step δ * latitude) -
        (latitude * step δ - step δ * latitude) * latitude) (basis i)))
      (𝓝[>] 0) (𝓝 (((1/2:ℂ) • (1-latitude^2 : Op)) (basis i))) := by
  have h := mode_basis i
  have hh := (latitude.continuous.continuousAt.tendsto.comp h.ncomm_limit).sub
    (h.downward.ncomm_limit.add h.upward.ncomm_limit)
  dsimp only [Function.comp_apply] at hh
  rw [potential_identity] at hh
  refine hh.congr' (Eventually.of_forall fun δ => ?_)
  dsimp only
  rw [← map_add, show lower (basis i) + raise (basis i) = latitude (basis i) from rfl,
    ncomm_eq, smul_apply, smul_apply, map_smul, ← smul_sub]
  rfl

theorem latitude_first_limit (i : ℕ) :
    Tendsto (fun δ : ℝ => ((δ⁻¹ : ℝ) : ℂ) •
      ((latitude * step δ - step δ * latitude) (basis i))) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ht.ofReal.smul (mode_basis i).ncomm_limit
  rw [Complex.ofReal_zero, zero_smul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have he : (δ:ℂ) * (↑((δ^2)⁻¹:ℝ):ℂ) = ↑(δ⁻¹:ℝ) := by
    change 0 < δ at hδ
    norm_cast
    field_simp
  rw [ncomm_eq, smul_apply, smul_smul, he]

private theorem step_vary {x : ℝ → Modes} {v : Modes}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 v)) :
    Tendsto (fun δ => step δ (x δ)) (𝓝[>] (0:ℝ)) (𝓝 v) := by
  have hv := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (step_strong v)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hx).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun δ => ?_) hh
  refine (triangle _ (step δ v) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact contraction (step_norm _) _

theorem latitude_mixed_limit (i : ℕ) :
    Tendsto (fun δ : ℝ => (((δ^2)⁻¹ : ℝ) : ℂ) •
      (((latitude * step δ - step δ * latitude) * step δ -
        step δ * (latitude * step δ - step δ * latitude)) (basis i)))
      (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (p i.sqrt) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (p_tendsto _)
  have hm := (mode_basis i).ncomm_limit
  have hh := (hp.ofReal.smul hm).sub (step_vary hm)
  rw [Complex.ofReal_one, one_smul, sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const
    (by positivity : 0 < Real.pi/4)] with δ hδ hd
  rw [← map_smul, ← step_basis δ hδ hd i, ncomm_eq, smul_apply, smul_apply, map_smul,
    ← smul_sub]
  rfl

end Pendulum.Spherical
