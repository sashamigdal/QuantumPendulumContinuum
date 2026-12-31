module

public import Spherical.Tilting

/-!
# Transfer of normalized commutators under a change of polar axis

Pullback by an orthogonal change of coordinates acts isometrically on
the coefficient space. It preserves the free spherical step and maps
the polar height multiplier to the chosen directional coordinate.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory ContinuousLinearMap

def spin (g : Frame) : Modes →ₗᵢ[ℂ] Modes :=
  fourier.toLinearIsometry.comp ((Lp.compMeasurePreservingₗᵢ ℂ (act g)
    (act_preserving g)).comp fourier.symm.toLinearIsometry)

private def pull (g : Frame) (f : C(Point,ℂ)) : C(Point,ℂ) :=
  ⟨fun x => f (act g x),f.continuous.comp (act_right _)⟩

private theorem spin_apply (g : Frame) (f : C(Point,ℂ)) :
    spin g (transformC f) = transformC (pull g f) := by
  change fourier (Lp.compMeasurePreserving _ (act_preserving g)
    (fourier.symm (fourier (includeC f)))) = fourier (includeC _)
  rw [fourier.symm_apply_apply]
  apply congrArg fourier
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (act_preserving g)).trans ?_
  filter_upwards [(act_preserving g).quasiMeasurePreserving.ae (includeC_ae f),
    includeC_ae (pull g f)] with x hx hy
  exact hx.trans hy.symm

private theorem spin_inverse (g : Frame) (v : Modes) : spin g (spin g⁻¹ v) = v := by
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih f =>
    rw [spin_apply,spin_apply]
    congr 1
    ext x
    simp only [pull,ContinuousMap.coe_mk,← act_mul,inv_mul_cancel,act_one]

def Intertwines (g : Frame) (A B : Op) : Prop := ∀ v, A (spin g v) = spin g (B v)

namespace Intertwines
variable {g : Frame} {A B C D : Op}

theorem one (g : Frame) : Intertwines g 1 1 := fun _ => rfl

theorem mul (ha : Intertwines g A B) (hc : Intertwines g C D) :
    Intertwines g (A*C) (B*D) := by
  intro v
  change A (C (spin g v)) = spin g (B (D v))
  rw [hc v,ha]

theorem sub (ha : Intertwines g A B) (hc : Intertwines g C D) :
    Intertwines g (A-C) (B-D) := by
  intro v
  change A (spin g v) - C (spin g v) = spin g (B v - D v)
  rw [ha v,hc v,map_sub]

theorem smul (ha : Intertwines g A B) (s : ℂ) :
    Intertwines g (s • A) (s • B) := by
  intro v
  change s • A (spin g v) = spin g (s • B v)
  rw [ha v,map_smul]

theorem commutator (ha : Intertwines g A B) (hc : Intertwines g C D) :
    Intertwines g (bracket A C) (bracket B D) := (ha.mul hc).sub (hc.mul ha)

theorem free (g : Frame) {d : ℝ} (hd : 0 < d ∧ d ≤ Real.pi/4) :
    Intertwines g (step d) (step d) := by
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    rw [spin_apply,← transformC_step hd.1 hd.2,← transformC_step hd.1 hd.2,spin_apply]
    congr 1
    ext x
    exact (average_act d f g x).symm

theorem coord (e : Point) : Intertwines (frame e) (coordOp e) latitude := by
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    have hz : latitude (transformC f) = transformC (Zfun * f) := by
      rw [← latitude_matrix]; exact Weight.matrix_ofC _ _
    rw [spin_apply,← transformC_coord,hz,spin_apply]
    congr 1
    ext x
    change (↑(inner ℝ e.val x.val):ℂ) * f (act (frame e) x) =
      (↑(height (act (frame e) x)):ℂ) * f (act (frame e) x)
    rw [height_frame]

theorem strong {X Y : ℕ → Op} (hAB : Intertwines g A B)
    (hxy : ∀ᶠ n in atTop, Intertwines g (X n) (Y n)) (h : Strong Y B) :
    Strong X A := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨⟨C,?_⟩,fun v => ?_⟩
  · filter_upwards [hxy,hC] with n hn hc
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hc)
    intro v
    have he := hn (spin g⁻¹ v)
    rw [spin_inverse] at he
    rw [he,LinearIsometry.norm_map]
    simpa using (Y n).le_of_opNorm_le hc (spin g⁻¹ v)
  · have he := hAB (spin g⁻¹ v)
    rw [spin_inverse] at he
    rw [he]
    refine ((spin g).continuous.continuousAt.tendsto.comp (h.point (spin g⁻¹ v))).congr' ?_
    filter_upwards [hxy] with n hn
    simpa only [Function.comp_apply,spin_inverse] using (hn (spin g⁻¹ v)).symm

end Intertwines

private theorem resolve_axis (e : Point) (a z : ℝ) :
    ∃ u : Point, a • north.val + z • e.val = ‖a • north.val + z • e.val‖ • u.val := by
  generalize a • north.val + z • e.val = v
  by_cases hv : v = 0
  · exact ⟨north,by simp [hv]⟩
  have h : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨⟨‖v‖⁻¹ • v,by simpa using h⟩,?_⟩
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm

private theorem resolve_coord (e u : Point) (a z r : ℝ)
    (h : a • north.val + z • e.val = r • u.val) :
    a • latitude + z • coordOp e = r • coordOp u := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using transformC_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    have hz : latitude (transformC f) = transformC (Zfun * f) := by
      rw [← latitude_matrix]; exact Weight.matrix_ofC _ _
    change a • latitude (transformC f) + z • coordOp e (transformC f) = r • coordOp u (transformC f)
    rw [hz,← transformC_coord,← transformC_coord,← map_smul_of_tower,← map_smul_of_tower,
      ← map_smul_of_tower,← map_add]
    congr 1
    ext x
    have hh := congrArg (fun y => inner ℝ y x.val) h
    simp only [inner_add_left,real_inner_smul_left,show inner ℝ north.val x.val = height x
      from axis_inner 0 _] at hh
    change a • ((height x:ℂ)*f x) + z • ((inner ℝ e.val x.val:ℂ)*f x) =
      r • ((inner ℝ u.val x.val:ℂ)*f x)
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul,add_mul,mul_assoc] using
      congrArg (fun y : ℝ => (y:ℂ)*f x) hh

private theorem resolve_tilt (e : Point) (a z : ℝ) :
    ∃ u : Point, ∃ r : ℝ, Intertwines (frame u) (tiltGenerator e a z) (generator r) ∧
      Intertwines (frame u) (tiltPotential e a z) (potential r) := by
  obtain ⟨u,hu⟩ := resolve_axis e a z
  let r := ‖a • north.val + z • e.val‖
  have h := resolve_coord e u a z r hu
  have he : tiltGenerator e a z = scale r • coordOp u := by
    have hh (A : Op) (c : ℝ) : scale 1 • (c • A) = scale c • A := by
      rw [← Complex.coe_smul,smul_smul]
      congr 1
      simp [scale]
      ring
    have hr := congrArg (fun T : Op => scale 1 • T) h
    simp only [smul_add,hh] at hr
    exact hr
  refine ⟨u,r,he.symm ▸ ((Intertwines.coord u).smul (scale r)),?_⟩
  have hv : tiltPotential e a z = (-(r:ℂ)^2 / 16) • (1 - coordOp u ^ 2) := by
    rw [tiltPotential,h,← Complex.coe_smul,smul_pow,← smul_sub,smul_smul]
    congr 1
    ring
  rw [hv,sq (coordOp u),potential,sq (latitude:Op)]
  exact ((Intertwines.one _).sub ((Intertwines.coord u).mul (Intertwines.coord u))).smul _

theorem tilt_fixed_strong {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < δ n) (e : Point) (a z : ℝ) :
    let Y := tiltGenerator e a z
    Strong (fun n => (δ n)⁻¹ • bracket Y (step (δ n))) 0 ∧
    Strong (fun n => ((δ n)^2)⁻¹ • bracket (bracket Y (step (δ n))) (step (δ n))) 0 ∧
    Strong (fun n => ((δ n)^2)⁻¹ • bracket Y (bracket Y (step (δ n))))
      ((2:ℝ) • tiltPotential e a z) := by
  obtain ⟨u,r,hy,hv⟩ := resolve_tilt e a z
  have hz : Intertwines (frame u) 0 0 := fun v => (map_zero _).symm
  have hw : Intertwines (frame u) ((2:ℝ) • tiltPotential e a z) ((2:ℝ) • potential r) := by
    simpa only [Complex.coe_smul] using hv.smul ((2:ℝ):ℂ)
  have hs : ∀ᶠ n in atTop, Intertwines (frame u) (step (δ n)) (step (δ n)) := by
    filter_upwards [hp,hd.eventually_le_const (by positivity : 0 < Real.pi/4)] with n hn hu
    exact .free _ ⟨hn,hu⟩
  refine ⟨hz.strong ?_ (first_strong hd hp (tendsto_const_nhds (x := r))),
    hz.strong ?_ (mixed_strong hd hp (tendsto_const_nhds (x := r))),
    hw.strong ?_ (second_strong hd hp (tendsto_const_nhds (x := r)))⟩
  · filter_upwards [hs] with n hn
    simpa only [Complex.coe_smul] using (hy.commutator hn).smul (((δ n)⁻¹:ℝ):ℂ)
  · filter_upwards [hs] with n hn
    simpa only [Complex.coe_smul] using
      ((hy.commutator hn).commutator hn).smul ((((δ n)^2)⁻¹:ℝ):ℂ)
  · filter_upwards [hs] with n hn
    simpa only [Complex.coe_smul] using
      (hy.commutator (hy.commutator hn)).smul ((((δ n)^2)⁻¹:ℝ):ℂ)

end Pendulum.Spherical
