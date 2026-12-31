module

public import Spherical.DifferenceTrace
public import Spherical.WeakInsertion

/-!
# The outgoing edge of a marked arc

In the first pair of the arc replace the first free step by the
scaled coordinate increment. The remaining half phases and the
other step preserve the energy bound. Their adjoints converge to
the positive half phase. Consequently the limiting operator acts as
U_b [Δ/4, Mₑ] U_b⁻¹ K on testing against U_b times a harmonic.
The two endpoint factors stay to the left of their outgoing arcs.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap Filter Topology

theorem phase_adjoint (b : ℝ) : adjoint (phase b) = phase (-b) := by
  rw [← star_eq_adjoint,phase,NormedSpace.star_exp,skewAdjoint.mem_iff.mp (gen_skew b),
    phase,phase_neg]

/-- First pair with its first edge carrying δ⁻² times the increment. -/
def markedPair (δ b : ℝ) (e : Point) : Op :=
  (phase b * scaledDifference δ e * phase (-b)) * (phase (-b) * step δ * phase b)

private def buffer (δ b : ℝ) := phase (-b) * (phase (-b) * step δ * phase b)

private theorem buffer_energy (B : ℝ) :
    ∃ D : ℝ, ∀ {δ b : ℝ}, 0 < δ → δ ≤ Real.pi/4 → |b| ≤ B →
      EnergyBound δ D (buffer δ b) := by
  obtain ⟨C,_,h⟩ := energy_phase B
  refine ⟨C*(C*(1+1)*(C+1)+1), fun {δ b} hd hu hb => ?_⟩
  have h' := h (b := -b) hd hu (by rwa [abs_neg])
  exact h'.mul ((h'.mul (energy_step hd hu) hd).mul (h hd hu hb) hd) hd

private theorem buffer_limit {δ b : ℕ → ℝ} {b₀ : ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Strong (fun n => adjoint (buffer (δ n) (b n))) (adjoint (phase (-b₀))) := by
  have hu := Strong.of_norm (phase_continuous.continuousAt.tendsto.comp hb)
  have hv := Strong.of_norm (phase_continuous.continuousAt.tendsto.comp hb.neg)
  have hw : Strong (fun n => adjoint (step (δ n))) 1 := by
    refine ⟨⟨1,.of_forall fun n => by rw [LinearIsometryEquiv.norm_map]; exact step_norm _⟩,
      fun v => ((step_mark δ hd).strong v).congr' ?_⟩
    filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n hn h
    rw [step_adjoint _ hn h]
  have h := (hv.mul (hw.mul hu)).mul hu
  have h₁ : phase (-b₀) * phase b₀ = 1 := by simpa using phase_cancel (-b₀)
  have hm (P Q : Op) : adjoint (P*Q) = adjoint Q * adjoint P := adjoint_comp _ _
  simp only [buffer,hm,phase_adjoint,neg_neg]
  simpa only [Function.comp_apply,Pi.neg_apply,one_mul,h₁] using h

/-- Characterization by the adjoint on phase-shifted spherical harmonics. -/
def GaugedDerivative (e : Point) (b t : ℝ) (K : Op) : Prop :=
  ∀ i, adjoint K (phase b (axialMode e i)) =
    -(adjoint (rotor b t) (phase b (differenceGenerator e i)))

variable {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}
  (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
  (hb : Tendsto b atTop (𝓝 b₀))
  (hr : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))

include ht hd hp hb hr

theorem markedPair_limit (e : Point) :
    ∃ K : Op, HS K ∧ GaugedDerivative e b₀ t K ∧
      Strong (fun n => adjoint (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n)) (adjoint K) ∧
      ∃ M : ℝ, ∀ᶠ n in atTop,
        HS (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n) ∧
        hsNorm (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n) ≤ M := by
  obtain ⟨D,hD⟩ := buffer_energy (|b₀|+1)
  have he : ∀ᶠ n in atTop, EnergyBound (δ n) D (buffer (δ n) (b n)) := by
    filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4),
      hb.abs.eventually_le_const (show |b₀| < |b₀|+1 by linarith)] with n hn hu h
    exact hD hn hu h
  obtain ⟨L,hL,h,hg⟩ := scaledDifference_insert_limit ht hd hp hb hr e he (buffer_limit hd hp hb)
  obtain ⟨M,_,hM⟩ := scaledDifference_eventually ht hd hp hb hr e he
  have hm (P Q : Op) : adjoint (P*Q) = adjoint Q * adjoint P := adjoint_comp _ _
  have heq (d z : ℝ) (k : ℕ) :
      markedPair d z e * pair d z ^ k =
        phase z * (scaledDifference d e * (buffer d z * pair d z ^ k)) := by
    simp only [markedPair,buffer,mul_assoc]
  simp only [heq]
  refine ⟨phase b₀ * L,hL.left _,?_,?_,M,?_⟩
  · intro i
    have h₁ : phase (-b₀) * phase b₀ = 1 := by simpa using phase_cancel (-b₀)
    rw [hm,phase_adjoint,mul_apply_eq_comp,← mul_apply_eq_comp (phase (-b₀)) (phase b₀),h₁]
    simpa only [phase_adjoint,neg_neg] using! hg i
  · have h₁ := Strong.of_norm ((adjoint.continuous.tendsto _).comp
      (phase_continuous.continuousAt.tendsto.comp hb))
    simp only [hm (phase _)]
    exact h.mul h₁
  · filter_upwards [hM] with n hn
    exact ⟨hn.1.left _, (hn.1.leftBound (phase (b n))).trans (by rw [phase_norm,one_mul]; exact hn.2)⟩

omit ht hd hp hb hr in
theorem GaugedDerivative.unique {e : Point} {b t : ℝ} {K L : Op}
    (hk : GaugedDerivative e b t K) (hl : GaugedDerivative e b t L) : K = L := by
  have he : (adjoint K * phase b).comp (axialTransform e) =
      (adjoint L * phase b).comp (axialTransform e) := by
    apply ContinuousLinearMap.ext_on dense_modes
    rintro _ ⟨i,rfl⟩
    exact (hk i).trans (hl i).symm
  have he' : adjoint K * phase b = adjoint L * phase b := by
    apply ContinuousLinearMap.ext
    exact fun v => congrFun ((axialTransform_dense e).equalizer
      (adjoint K * phase b).continuous (adjoint L * phase b).continuous
      (congrArg DFunLike.coe he)) v
  have h := congrArg (fun M : Op => M * phase (-b)) he'
  simp only [mul_assoc,phase_cancel,mul_one] at h
  exact adjoint.injective h

/-- The two-arc limit with an outgoing difference, a bounded insertion
at each mark, and a possibly varying field on the second arc. -/
theorem markedPair_trace_limit {c : ℕ → ℝ} {s : ℕ → ℕ} {u c₀ : ℝ} (hu : 0 < u)
    (hc : Tendsto c atTop (𝓝 c₀))
    (hs : Tendsto (fun n => 2 * ((s n : ℝ) * (δ n)^2)) atTop (𝓝 u)) (e : Point)
    {X Y : ℕ → Op} {U V : Op} (hx : Strong (fun n => adjoint (X n)) (adjoint U))
    (hy : Strong Y V) :
    ∃ K : Op, HS K ∧ GaugedDerivative e b₀ t K ∧
      Tendsto (fun n => diagonalTrace
        (X n * (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n) *
          (Y n * pair (δ n) (c n) ^ s n))) atTop
        (𝓝 (diagonalTrace (U * K * (V * rotor c₀ u)))) := by
  obtain ⟨K,hK,hg,h,M,hM⟩ := markedPair_limit ht hd hp hb hr e
  obtain ⟨C,hC⟩ := hx.bound
  have hleft : ∀ᶠ n in atTop,
      HS (X n * (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n)) ∧
      hsNorm (X n * (markedPair (δ n) (b n) e * pair (δ n) (b n) ^ r n)) ≤ C*M := by
    filter_upwards [hM,hC] with n hn hcn
    rw [LinearIsometryEquiv.norm_map] at hcn
    exact ⟨hn.1.left _,(hn.1.leftBound _).trans
      (mul_le_mul hcn hn.2 (Real.sqrt_nonneg _) ((norm_nonneg _).trans hcn))⟩
  have hhs := (block_hs hu hd hp hc hs).mono fun _ hn => hn.1
  refine ⟨K,hK,hg,form_limit_of_adjoint_vary hleft (hK.left U) ?_ ((rotor_hs c₀ hu).1.left V)
    (hhs.mono fun _ hn => hn.left _) (hy.on_hs_limit hhs (rotor_hs c₀ hu).1
      (block_limit hu hd hp hc hs))⟩
  have hm (P Q : Op) : adjoint (P*Q) = adjoint Q * adjoint P := adjoint_comp _ _
  simp only [hm (X _),hm U]
  exact h.mul hx

end Pendulum.Spherical
