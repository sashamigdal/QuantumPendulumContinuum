module

public import Spherical.FreeOperator
public import Spherical.HeatPositive
public import Spherical.PhaseFunction
public import Spherical.ClosedWalk
public import Spherical.PathMeasureRiesz

/-!
# The transition kernel for spherical Brownian motion

Time is measured for the generator Δ/4. The kernel is a density relative
to uniform probability. Its diagonal is the return mass of the free loop.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

def K (s : ℝ) := returnKernel (s/4)
def mass (T : ℝ) := ∑' l : ℕ, (2*(l:ℝ)+1) * freeHeat T l

theorem mass_pos {T : ℝ} (h : 0 < T) : 0 < mass T :=
  zero_lt_one.trans_le (free_trace_ge_one h)

theorem K_real {t : ℝ} (ht : 0 < t) (x y : Point) :
    K t (x,y) = (‖K t (x,y)‖ : ℂ) := by
  unfold K
  rw [returnKernel_norm _ (by positivity)]
  simpa [returnKernel_im _ (by positivity : 0 < t/4)] using
    (Complex.re_add_im (returnKernel (t/4) (x,y))).symm

theorem K_symm {t : ℝ} (ht : 0 < t) (x y : Point) : K t (x,y) = K t (y,x) :=
  returnKernel_symm _ (by positivity) _ _

theorem K_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun l => (freeHeat t l : ℂ) • zonalKernel l) (K t) := by
  simpa [K,show 4*(t/4) = t by ring] using returnKernel_sum (t/4) (by positivity)

theorem zonal_diag (l : ℕ) (x : Point) : zonalKernel l (x,x) = (2*(l:ℝ)+1 : ℝ) := by
  have h0 : leg l 0 = 1 := by
    have h := p_tendsto l
    have hc : Continuous (p l) := by
      unfold p leg
      fun_prop
    simpa [p] using tendsto_nhds_unique (hc.tendsto 0) h
  rw [zonalKernel_apply, real_inner_self_eq_norm_sq, point_norm]
  simp [h0]

theorem K_diag {T : ℝ} (ht : 0 < T) (x : Point) :
    K T (x,x) = (mass T : ℂ) := by
  rw [← (hasSum_apply (K_sum ht) (x,x)).tsum_eq, mass, Complex.ofReal_tsum]
  exact tsum_congr fun l => by rw [smul_apply,smul_eq_mul,zonal_diag,mul_comm,Complex.ofReal_mul]

theorem cint {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def mean : C(Point,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (⟨⟨fun f : C(Point,ℂ) => ∫ z, f z ∂uniform, by
      intro f g
      exact integral_add (cint f.continuous) (cint g.continuous)⟩,
      by intro c f; exact integral_const_mul c f⟩ : C(Point,ℂ) →ₗ[ℂ] ℂ)
    1 fun f => by
      change ‖∫ z, f z ∂uniform‖ ≤ 1 * ‖f‖
      simpa only [one_mul, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := uniform)
          (ae_of_all _ (fun z => f.norm_coe_le_norm z))

theorem param {X : Type} [TopologicalSpace X] {f : X → Point → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun u => ∫ y, f u y ∂uniform :=
  mean.continuous.comp (ContinuousMap.curry (⟨_,hf⟩ : C(X × Point,ℂ))).continuous

def q (t : ℝ) : C(Point,ℂ) →L[ℂ] C(Point,ℂ) :=
  LinearMap.mkContinuous
    ({ toFun f := ⟨fun x => ∫ y, K t (x,y) * f y ∂uniform,
        param (by unfold Function.uncurry; fun_prop)⟩
       map_add' := by
        intro f g
        ext x : 1
        simp only [ContinuousMap.coe_mk,add_apply,mul_add]
        exact integral_add (cint (by fun_prop)) (cint (by fun_prop))
       map_smul' := by
        intro c f
        ext x : 1
        simp only [ContinuousMap.coe_mk,smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c,integral_const_mul] } : C(Point,ℂ) →ₗ[ℂ] C(Point,ℂ))
    ‖K t‖ fun f => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      change ‖∫ y, K t (x,y)*f y ∂uniform‖ ≤ _
      simpa using norm_integral_le_of_norm_le_const (μ := uniform)
        (f := fun y => K t (x,y)*f y) (C := ‖K t‖ * ‖f‖)
        (.of_forall fun y => (norm_mul_le _ _).trans (mul_le_mul
          ((K t).norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))

theorem q_apply (t : ℝ) (f : C(Point,ℂ)) (x : Point) :
    q t f x = ∫ y, K t (x,y)*f y ∂uniform := rfl

theorem q_mode {t : ℝ} (ht : 0 < t) (i : ℕ) :
    q t (mode i) = (freeHeat t i.sqrt : ℂ) • mode i := by
  ext x : 1
  rw [q_apply,K,returnKernel_mode _ (by positivity),show 4*(t/4)=t by ring]
  rfl

theorem fourier_q {t : ℝ} (ht : 0 < t) (f : C(Point,ℂ)) :
    transformC (q t f) = heatOp t (transformC f) := by
  have e : transformC.comp (q t) = (heatOp t).comp transformC := by
    apply ContinuousLinearMap.ext_on dense_modes
    rintro _ ⟨i,rfl⟩
    change transformC (q t (mode i)) = heatOp t (transformC (mode i))
    rw [q_mode ht,map_smul,transformC_mode,heatOp_basis ht.le]
  exact DFunLike.congr_fun e f

def row (x : Point) : C(Point × Point,ℂ) →L[ℂ] C(Point,ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun y => (x,y),by fun_prop⟩

theorem q_zonal {s : ℝ} (hs : 0 < s) (x : Point) (l : ℕ) :
    q s (row x (zonalKernel l)) = (freeHeat s l : ℂ) • row x (zonalKernel l) := by
  rw [zonalKernel_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e (i : ℕ) : row x ((star (mode i)).comp ContinuousMap.fst *
      (mode i).comp ContinuousMap.snd) = conj (mode i x) • mode i := rfl
  rw [e,map_smul,q_mode hs,Nat.sqrt_add_eq l (by rw [Finset.mem_range] at hj; omega),smul_comm]

theorem K_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : Point) :
    (∫ y, K s (x,y) * K t (y,z) ∂uniform) = K (s+t) (x,z) := by
  have h : q s (row z (K t)) = row z (K (s+t)) := by
    change ((q s).comp (row z)) (K t) = _
    rw [← ((K_sum ht).mapL ((q s).comp (row z))).tsum_eq,
      ← ((K_sum (add_pos hs ht)).mapL (row z)).tsum_eq]
    refine tsum_congr fun l => ?_
    rw [map_smul,ContinuousLinearMap.comp_apply,q_zonal hs,smul_smul,map_smul,
      ← Complex.ofReal_mul]
    congr 2
    unfold freeHeat
    rw [← Real.exp_add]
    ring_nf
  simp_rw [K_symm ht _ z]
  rw [K_symm (add_pos hs ht) x z]
  exact DFunLike.congr_fun h x

end Pendulum.Spherical.Loop
