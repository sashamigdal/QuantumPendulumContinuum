module

public import Spherical.DifferenceModes
public import Spherical.Rotor

/-!
# Weak convergence after smoothing a scaled difference

The adjoints converge strongly on rotated harmonics. The uniform
Hilbert–Schmidt bound extends convergence to every test vector and
places the limit in the same ideal. In particular the action of the
distributional commutator on the limiting rotor determines the result.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

theorem HS.op_le {A : Op} (ha : HS A) : ‖A‖ ≤ hsNorm A := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  change ‖A v‖^2 ≤ (hsNorm A * ‖v‖)^2
  rw [mul_pow, ← ha.adjoint_norm, hsNorm, Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  have h : Summable (fun i => ‖ContinuousLinearMap.adjoint A (basis i)‖^2) := ha.adjoint
  refine hasSum_le ?_ (parseval (A v)) (h.hasSum.mul_right _)
  intro i
  simp only [← basis_inner i (A v), ← adjoint_inner_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

private theorem strong_dense_extension {X : ℕ → Op} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ‖X n‖ ≤ M) (e : Point)
    (hx : ∀ i, ∃ w, Tendsto (fun n => X n (axialMode e i)) atTop (𝓝 w)) :
    ∃ A : Op, Strong X A := by
  let D := axialTransform e '' (Submodule.span ℂ (Set.range mode) : Set C(Point,ℂ))
  have hd : Dense D := (axialTransform_dense e).dense_image (axialTransform e).continuous dense_modes
  have hD : ∀ v ∈ D, ∃ w, Tendsto (fun n => X n v) atTop (𝓝 w) := by
    rintro _ ⟨f,hf,rfl⟩
    change f ∈ Submodule.span ℂ (Set.range mode) at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact hx i
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨u,h₁⟩ := h₁
      obtain ⟨v,h₂⟩ := h₂
      exact ⟨u+v,by simpa only [map_add] using h₁.add h₂⟩
    | smul a x _ h =>
      obtain ⟨u,h⟩ := h
      exact ⟨a • u,by simpa only [map_smul] using h.const_smul a⟩
  have ht (v : Modes) : ∃ w, Tendsto (fun n => X n v) atTop (𝓝 w) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨u,hu,hvu⟩ := Metric.mem_closure_iff.mp (hd v) (ε / (3*(M+1))) (by positivity)
    obtain ⟨w,hw⟩ := hD u hu
    have hv : M * dist v u < ε/3 := by
      rw [lt_div_iff₀ (by positivity)] at hvu
      linarith [dist_nonneg (x := v) (y := u)]
    have hm : ∀ᶠ n in atTop, dist (X n v) (X n u) < ε/3 := by
      filter_upwards [hb] with n hn
      rw [dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at hv
      exact ((X n).le_of_opNorm_le hn _).trans_lt hv
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.and (Metric.tendsto_nhds.mp hw (ε/6) (by positivity)))
    refine ⟨N, fun m hm n hn => ?_⟩
    have h₁ := hN m hm
    have h₂ := hN n hn
    have h₃ := dist_triangle_right (X m v) (X n v) w
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,dist_triangle (X m v) (X m u) w,
      dist_triangle (X n v) (X n u) w]
  choose F hF using ht
  let L : Modes →ₗ[ℂ] Modes :=
    { toFun := F
      map_add' x y := tendsto_nhds_unique_of_eventuallyEq (hF _) ((hF x).add (hF y))
        (.of_forall fun n => map_add (X n) x y)
      map_smul' c x := tendsto_nhds_unique_of_eventuallyEq (hF _) ((hF x).const_smul c)
        (.of_forall fun n => map_smul (X n) c x) }
  have h : ∀ v, ‖L v‖ ≤ M * ‖v‖ := fun v =>
    le_of_tendsto (hF v).norm (hb.mono fun _ hn => le_of_opNorm_le _ hn _)
  exact ⟨L.mkContinuous M h, ⟨⟨M,hb⟩,hF⟩⟩

variable {δ b : ℕ → ℝ} {r : ℕ → ℕ} {t b₀ : ℝ}
  (ht : 0 < t) (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n)
  (hb : Tendsto b atTop (𝓝 b₀))
  (hr : Tendsto (fun n => 2 * ((r n : ℝ) * (δ n)^2)) atTop (𝓝 t))

include ht hd hp hb hr

theorem pair_adjoint_strong :
    Strong (fun n => adjoint (pair (δ n) (b n) ^ r n)) (adjoint (rotor b₀ t)) := by
  apply Strong.of_norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (block_limit ht hd hp hb hr)
  filter_upwards [block_hs ht hd hp hb hr] with n hn
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hn.2.op_le

theorem scaledDifference_eventually (e : Point) {D : ℝ} {A : ℕ → Op}
    (he : ∀ᶠ n in atTop, EnergyBound (δ n) D (A n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      HS (scaledDifference (δ n) e * (A n * pair (δ n) (b n) ^ r n)) ∧
      hsNorm (scaledDifference (δ n) e * (A n * pair (δ n) (b n) ^ r n)) ≤ M := by
  obtain ⟨M,hM,h⟩ := scaledDifference_insert_hs (by positivity : 0 < t/4) t (|b₀|+1) D
  refine ⟨M,hM,?_⟩
  filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4), he,
    hr.eventually_const_le (show t/2 < t by linarith),hr.eventually_le_const (show t < 2*t by linarith),
    hb.abs.eventually_le_const (show |b₀| < |b₀|+1 by linarith),
    (pairs_grow ht hd hr).eventually (eventually_ge_atTop 4)] with n hn hu ha h₁ h₂ hf hk
  exact h hn hu hf hk (by linarith) (by linarith) ha e

/-- Strong convergence of the adjoints of the smoothed difference.
The equation on axial modes identifies the limit even when the
intervening product has a nontrivial limiting action. -/
theorem scaledDifference_insert_limit (e : Point) {D : ℝ} {A : ℕ → Op} {V : Op}
    (he : ∀ᶠ n in atTop, EnergyBound (δ n) D (A n))
    (ha : Strong (fun n => adjoint (A n)) (adjoint V)) :
    ∃ L : Op, HS L ∧
      Strong (fun n => adjoint (scaledDifference (δ n) e * (A n * pair (δ n) (b n) ^ r n)))
        (adjoint L) ∧
      ∀ i, adjoint L (axialMode e i) =
        -(adjoint (rotor b₀ t) (adjoint V (differenceGenerator e i))) := by
  let X := fun n => adjoint (scaledDifference (δ n) e * (A n * pair (δ n) (b n) ^ r n))
  obtain ⟨M,hM,h⟩ := scaledDifference_eventually ht hd hp hb hr e he
  have hs : ∀ᶠ n in atTop, HS (X n) ∧ hsNorm (X n) ≤ M := by
    filter_upwards [h] with n hn
    exact ⟨hn.1.adjoint,hn.1.adjoint_norm.trans_le hn.2⟩
  have hT := (pair_adjoint_strong ht hd hp hb hr).mul ha
  have hm (i : ℕ) : Tendsto (fun n => X n (axialMode e i)) atTop
      (𝓝 (-(adjoint (rotor b₀ t) (adjoint V (differenceGenerator e i))))) := by
    have hg := (scaledDifference_mode_limit e i).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hd,hp⟩)
    refine (hT.vary hg).neg.congr' ?_
    filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n hn hu
    have hm (P Q : Op) : adjoint (P*Q) = adjoint Q * adjoint P := adjoint_comp _ _
    simp only [X, hm, scaledDifference_skew hn hu,mul_apply_eq_comp,neg_apply,map_neg,
      Function.comp_apply]
  obtain ⟨K,hK⟩ := strong_dense_extension hM (hs.mono fun _ hn => hn.1.op_le.trans hn.2)
    e (fun i => ⟨_,hm i⟩)
  refine ⟨adjoint K, (strong_hs hs hK.point).1.adjoint, ?_⟩
  rw [adjoint_adjoint]
  exact ⟨hK,fun i => tendsto_nhds_unique (hK.point _) (hm i)⟩

theorem scaledDifference_adjoint_limit (e : Point) :
    ∃ L : Op, HS L ∧
      Strong (fun n => adjoint (scaledDifference (δ n) e * pair (δ n) (b n) ^ r n)) (adjoint L) ∧
      ∀ i, adjoint L (axialMode e i) = -(adjoint (rotor b₀ t) (differenceGenerator e i)) := by
  have ha : Strong (fun _ : ℕ => adjoint (1 : Op)) (adjoint 1) := Strong.of_norm tendsto_const_nhds
  simpa only [one_mul, adjoint_one, one_apply] using!
    scaledDifference_insert_limit ht hd hp hb hr e (A := fun _ => 1) (V := 1)
      (hp.mono fun _ hn => energy_id hn) ha

end Pendulum.Spherical
