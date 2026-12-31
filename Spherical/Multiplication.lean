module

public import Spherical.Orthogonal
public import Spherical.Weight
public import Spherical.Oblique

/-!
# Identification on bounded Borel representatives

Multiplication is first defined on the geometric L² space. Conjugation by
the spherical transform gives the matrix for an arbitrary vertex weight.
Averaging has the specified diagonal action, including on discontinuous
bounded Borel functions, by the symmetry of the joint distribution.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Weight

theorem mem (w : Weight) : MemLp w 2 uniform := by
  obtain ⟨M,h⟩ := w.bounded
  exact MemLp.of_bound w.measurable.aestronglyMeasurable M (.of_forall h)

def vec (w : Weight) : SphereL2 := w.mem.toLp w

theorem vec_ae (w : Weight) : ⇑w.vec =ᵐ[uniform] w.val := w.mem.coeFn_toLp

theorem vec_ofC (f : C(Point,ℂ)) : (ofC f).vec = includeC f :=
  Lp.ext ((ofC f).vec_ae.trans (includeC_ae f).symm)

theorem coeff_integral (w : Weight) (i : ℕ) :
    fourier w.vec i = ∫ x, conj (mode i x) * w x ∂uniform := by
  rw [fourier_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeC_ae (mode i), w.vec_ae] with x hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]

theorem product_mem (w : Weight) (f : SphereL2) :
    MemLp (fun x => w x * f x) 2 uniform := by
  obtain ⟨M,h⟩ := w.bounded
  refine (Lp.memLp f).of_le_mul (c := M)
    (w.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

def prodVec (w : Weight) (f : SphereL2) := (w.product_mem f).toLp _

theorem prodVec_ae (w : Weight) (f : SphereL2) :
    ⇑(w.prodVec f) =ᵐ[uniform] fun x => w x * f x := (w.product_mem f).coeFn_toLp

def multiplierLinear (w : Weight) : SphereL2 →ₗ[ℂ] SphereL2 where
  toFun := w.prodVec
  map_add' f g := by
    apply Lp.ext
    filter_upwards [w.prodVec_ae (f+g), Lp.coeFn_add f g, Lp.coeFn_add (w.prodVec f) (w.prodVec g),
      w.prodVec_ae f, w.prodVec_ae g] with x h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' a f := by
    change w.prodVec (a • f) = a • w.prodVec f
    apply Lp.ext
    filter_upwards [w.prodVec_ae (a • f), Lp.coeFn_smul a f, Lp.coeFn_smul a (w.prodVec f),
      w.prodVec_ae f] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring

def multiplier (w : Weight) : SphereL2 →L[ℂ] SphereL2 :=
  w.multiplierLinear.mkContinuous (Classical.choose w.bounded) <| by
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂uniform, ‖w.prodVec f x‖ ≤ _ * ‖f x‖
    filter_upwards [w.prodVec_ae f] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (Classical.choose_spec w.bounded x) (norm_nonneg _)

theorem multiplier_ae (w : Weight) (f : SphereL2) :
    ⇑(w.multiplier f) =ᵐ[uniform] fun x => w x * f x := w.prodVec_ae f

def matrix (w : Weight) : Op :=
  fourier.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (w.multiplier.comp fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem matrix_apply (w : Weight) (f : SphereL2) :
    w.matrix (fourier f) = fourier (w.multiplier f) := by
  change fourier (w.multiplier (fourier.symm (fourier f))) = _
  rw [fourier.symm_apply_apply]

theorem matrix_ofC (f g : C(Point,ℂ)) :
    (ofC f).matrix (fourier (includeC g)) = fourier (includeC (f * g)) := by
  rw [matrix_apply]
  congr 1
  apply Lp.ext
  filter_upwards [(ofC f).multiplier_ae (includeC g), includeC_ae g, includeC_ae (f*g)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

def avg (w : Weight) (β : ℝ) : Weight where
  val := avgFun β w
  measurable := avgFun_measurable β w.measurable
  bounded := by
    obtain ⟨M,h⟩ := w.bounded
    exact ⟨M, avgFun_bound β w.measurable h⟩

theorem fourier_avg (w : Weight) (β : ℝ) (h : 0 < β ∧ β < Real.pi) :
    fourier (w.avg β).vec = fullStep β (fourier w.vec) := by
  apply lp.ext
  funext i
  rw [fullStep_apply β h, coeff_integral, coeff_integral]
  obtain ⟨M,hM⟩ := w.bounded
  have hc : Continuous (fun x => conj (mode i x)) := by fun_prop
  have hb : ∀ x, ‖conj (mode i x)‖ ≤ ‖mode i‖ :=
    fun x => by rw [RCLike.norm_conj]; exact (mode i).norm_coe_le_norm x
  change (∫ x, conj (mode i x) * avgFun β w x ∂uniform) = _
  rw [avgFun_symmetric β hc.measurable w.measurable hb hM, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change average β (star (mode i)) x * w x = _
  rw [average_conj_mode, mul_assoc]

end Weight

theorem fourier_average (β : ℝ) (h : 0 < β ∧ β < Real.pi) (f : C(Point,ℂ)) :
    fourier (includeC (average β f)) = fullStep β (fourier (includeC f)) := by
  rw [← Weight.vec_ofC f, ← Weight.fourier_avg _ β h, ← Weight.vec_ofC (average β f)]
  rfl

end Pendulum.Spherical
