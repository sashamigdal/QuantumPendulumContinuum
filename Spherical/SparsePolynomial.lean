module

public import Spherical.DiagonalContact
public import Spherical.RadialMean
public import Spherical.IncrementLimit
public import Spherical.ContactReduction

/-!
# Polynomial insertions in a closed polygon integral

Test the oscillatory measure against products of at most d vertex functions
of sup norm at most one. A polynomial of degree r takes the bound for d+r
tests to one for d tests. This formulation handles sums, products and the
physical mean without enumerating monomials. In particular, taking an
average over all vertices costs one insertion, independently of N.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.SparsePolynomial
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Matrix

abbrev Marks (N : ℕ) := List (Fin N × C(Point,ℂ))

def product {N : ℕ} (L : Marks N) (X : Polygon N) : ℂ :=
  (L.map (fun p => p.2 (X p.1))).prod

@[fun_prop] theorem product_continuous {N : ℕ} (L : Marks N) :
    Continuous (product L) := by
  induction L with
  | nil => exact continuous_const (y := (1 : ℂ))
  | cons p L ih =>
    change Continuous (fun X : Polygon N => p.2 (X p.1) * product L X)
    fun_prop

/-- The estimate against all products of at most d bounded vertex functions. -/
def Tests {N : ℕ} (μ : Measure (Polygon N)) (φ : Polygon N → ℂ) (d : ℕ) (B : ℝ) :=
  ∀ L : Marks N, L.length ≤ d → (∀ p ∈ L, ‖p.2‖ ≤ 1) →
    ‖∫ X, product L X * φ X ∂μ‖ ≤ B

theorem Tests.mono {N d e : ℕ} {μ : Measure (Polygon N)} {φ : Polygon N → ℂ} {B : ℝ}
    (h : Tests μ φ d B) (he : e ≤ d) : Tests μ φ e B :=
  fun L hL => h L (hL.trans he)

theorem Tests.empty {N d : ℕ} {μ : Measure (Polygon N)} {φ : Polygon N → ℂ} {B : ℝ}
    (h : Tests μ φ d B) : ‖∫ X, φ X ∂μ‖ ≤ B := by
  simpa [product] using h [] (by simp) (by simp)

/-- The parameters over which every polynomial coefficient is bounded. -/
structure Params (β₀ : ℝ) where
  N : ℕ
  m : ℕ
  β : ℝ
  hN : 0 < N
  hm : m ≤ N
  h₀ : 0 < β₀
  hl : β₀ ≤ β
  hu : β < Real.pi

variable {β₀ : ℝ}

abbrev Family (β₀ : ℝ) (E : Type) := (p : Params β₀) → Polygon p.N → E

def Poly (f : Family β₀ ℝ) : Prop :=
  (∀ p, Continuous (f p)) ∧
  ∃ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (p : Params β₀) (k : ℕ) (μ : Measure (Polygon p.N)) [IsFiniteMeasure μ]
      (φ : Polygon p.N → ℂ), Continuous φ → ∀ B : ℝ, 0 ≤ B → Tests μ φ (k+d) B →
      Tests μ (fun X => (f p X:ℂ) * φ X) k (A*B)

namespace Poly
variable {f g : Family β₀ ℝ}

theorem bounded (a : Params β₀ → ℝ) (A : ℝ) (hA : ∀ p, |a p| ≤ A) :
    Poly (fun p _ => a p) := by
  refine ⟨fun _ => continuous_const,0,|A|,abs_nonneg _,?_⟩
  intro p k μ _ φ _ B hB H L hL h
  simp_rw [mul_left_comm (product L _) (a p : ℂ)]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((hA p).trans (le_abs_self A)) (H L hL h) (by positivity) (by positivity)

theorem const (a : ℝ) : Poly (β₀ := β₀) (fun _ _ => a) :=
  bounded _ |a| (fun _ => le_rfl)

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun p X => f p X * g p X) := by
  obtain ⟨cf,d,A,hA,Af⟩ := hf
  obtain ⟨cg,e,B,hB,Bg⟩ := hg
  refine ⟨fun p => (cf p).mul (cg p),d+e,A*B,by positivity,?_⟩
  intro p k μ _ φ hφ M hM H
  simp only [Complex.ofReal_mul,mul_assoc]
  rw [← Nat.add_assoc] at H
  exact Af p k μ _ ((Complex.continuous_ofReal.comp (cg p)).mul hφ)
    _ (mul_nonneg hB hM) (Bg p (k+d) μ φ hφ M hM H)

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun p X => f p X + g p X) := by
  obtain ⟨cf,d,A,hA,Af⟩ := hf
  obtain ⟨cg,e,B,hB,Bg⟩ := hg
  refine ⟨fun p => (cf p).add (cg p),d+e,A+B,by positivity,?_⟩
  intro p k μ _ φ hφ M hM H L hL h
  simp only [Complex.ofReal_add,add_mul,mul_add]
  have hf := Af p k μ φ hφ M hM (H.mono (by omega)) L hL h
  have hg := Bg p k μ φ hφ M hM (H.mono (by omega)) L hL h
  rw [integral_add]
  · exact (norm_add_le _ _).trans (add_le_add hf hg)
  · exact ((product_continuous L).mul ((Complex.continuous_ofReal.comp (cf p)).mul hφ)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ((product_continuous L).mul ((Complex.continuous_ofReal.comp (cg p)).mul hφ)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem neg (hf : Poly f) : Poly (fun p X => -(f p X)) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun p X => f p X - g p X) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem half (hf : Poly f) : Poly (fun p X => f p X / 2) := by
  simpa only [div_eq_mul_inv] using hf.mul (const ((2:ℝ)⁻¹))

theorem radius : Poly (β₀ := β₀) (fun p _ => polygonRadius p.β) := by
  apply bounded _ (polygonRadius β₀)
  intro p
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (half_pos p.h₀)
    (show β₀/2 < Real.pi by linarith [p.hl,p.hu,p.h₀])
  have h₂ : Real.sin (β₀/2) ≤ Real.sin (p.β/2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [p.h₀,Real.pi_pos]) (by linarith [p.hu])
      (by linarith [p.hl])
  have h₃ := h₁.trans_le h₂
  unfold polygonRadius
  rw [abs_of_pos (by positivity)]
  gcongr

theorem fraction : Poly (β₀ := β₀) (fun p _ => (p.m:ℝ) / p.N) := by
  apply bounded _ 1
  intro p
  have hN := p.hN
  rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact_mod_cast p.hm

theorem invN : Poly (β₀ := β₀) (fun p _ => (p.N:ℝ)⁻¹) := by
  apply bounded _ 1
  intro p
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast p.hN)

theorem halfInvN : Poly (β₀ := β₀) (fun p _ => 1 / (2*(p.N:ℝ))) := by
  simpa only [one_div,mul_inv_rev,div_eq_mul_inv,one_mul] using (invN (β₀ := β₀)).half

theorem comp_norm (i : Fin 3) : ‖component i‖ ≤ 1 :=
  (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1)).mpr (coordFun_bound _)

theorem coord (a : (p : Params β₀) → Fin p.N) (i : Fin 3) :
    Poly (fun p X => (X (a p)).val i) := by
  refine ⟨fun _ => by fun_prop,1,1,by norm_num,?_⟩
  intro p k μ _ φ _ B _ H L hL h
  have hm := H ((a p,component i)::L) (by simp [hL]) (by
    simpa only [List.forall_mem_cons] using And.intro (comp_norm i) h)
  simpa only [product,List.map_cons,List.prod_cons,component_apply,mul_assoc,one_mul,
    mul_left_comm ((↑(((_ : Polygon p.N) (a p)).val i)):ℂ)] using hm


theorem average (i : Fin 3) :
    Poly (β₀ := β₀) (fun p X => (p.N:ℝ)⁻¹ * ∑ j, (X j).val i) := by
  refine ⟨fun _ => by fun_prop,1,1,by norm_num,?_⟩
  intro p k μ _ φ hφ B _ H L hL h
  have hf (j : Fin p.N) :
      ‖∫ X, product L X * (↑((X j).val i) * φ X) ∂μ‖ ≤ B := by
    have hm := H ((j,component i)::L) (by simp [hL]) (by
      simpa only [List.forall_mem_cons] using And.intro (comp_norm i) h)
    simpa only [product,List.map_cons,List.prod_cons,component_apply,mul_assoc,
      mul_left_comm ((↑(((_ : Polygon p.N) j).val i)):ℂ)] using hm
  have hi (j : Fin p.N) : Integrable (fun X => product L X * (↑((X j).val i) * φ X)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    mul_assoc,Finset.sum_mul,mul_left_comm (product L _) (p.N:ℂ)⁻¹,Finset.mul_sum]
  simp_rw [← Finset.mul_sum _ _ (p.N:ℂ)⁻¹]
  have hN := p.hN
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j),norm_mul,norm_inv,
    Complex.norm_natCast,one_mul,inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hf j)).trans ?_)
  simp

end Poly

def Vec (f : Family β₀ Space) : Prop := ∀ i, Poly (fun p X => f p X i)

namespace Vec
variable {f g : Family β₀ Space}

theorem add (hf : Vec f) (hg : Vec g) : Vec (fun p X => f p X + g p X) :=
  fun i => (hf i).add (hg i)

theorem sub (hf : Vec f) (hg : Vec g) : Vec (fun p X => f p X - g p X) :=
  fun i => (hf i).sub (hg i)

theorem smul {a : Family β₀ ℝ} (ha : Poly a) (hf : Vec f) :
    Vec (fun p X => a p X • f p X) :=
  fun i => ha.mul (hf i)

theorem zero : Vec (β₀ := β₀) (fun _ _ => 0) := fun _ => Poly.const 0

theorem dot (hf : Vec f) (hg : Vec g) :
    Poly (fun p X => (f p X).ofLp ⬝ᵥ (g p X).ofLp) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))

theorem inner (hf : Vec f) (hg : Vec g) : Poly (fun p X => ⟪f p X,g p X⟫) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact hg.dot hf

theorem cross {u v : Family β₀ Space} (hf : Vec f) (hg : Vec g) (hu : Vec u) (hv : Vec v) :
    Poly (fun p X => ((f p X).ofLp ⨯₃ (g p X).ofLp) ⬝ᵥ ((u p X).ofLp ⨯₃ (v p X).ofLp)) := by
  simp only [cross_dot_cross]
  exact ((hf.dot hu).mul (hg.dot hv)).sub ((hf.dot hv).mul (hg.dot hu))

theorem vertex (k : Params β₀ → ℕ) : Vec (fun p X => (cyclePolygon p.N X (k p)).val) := by
  intro i
  simpa only [cyclePolygon,dite_eq_left (Nat.mod_lt _ (Params.hN _))] using
    Poly.coord (fun p : Params β₀ => ⟨k p % p.N,Nat.mod_lt _ p.hN⟩) i

theorem mean : Vec (β₀ := β₀) (fun p X => polygonMean p.β X) := by
  intro i
  have hp (p : Params β₀) (X : Polygon p.N) : polygonMean p.β X i =
      polygonRadius p.β * ((p.N:ℝ)⁻¹ * ∑ j, (X j).val i) := by
    rw [← axis_inner,← show (cartesian i).val = axis i from rfl,polygonMean_axis]
    simp only [axisMean,cartesian,axis_inner,← Finset.mul_sum]
    ring
  simp_rw [hp]
  exact Poly.radius.mul (Poly.average i)

theorem start (k : Params β₀ → ℕ) : Vec (fun p X => (markEdge p.β X (k p)).start) :=
  smul Poly.radius (vertex k)

theorem stop (k : Params β₀ → ℕ) : Vec (fun p X => (markEdge p.β X (k p)).stop) :=
  smul Poly.radius (vertex (fun p => k p + 1))

theorem jump (k : Params β₀ → ℕ) : Vec (fun p X => (markEdge p.β X (k p)).jump) :=
  (stop k).sub (start k)

theorem mid (k : Params β₀ → ℕ) : Vec (fun p X => (markEdge p.β X (k p)).mid) :=
  smul (Poly.const (1/2)) ((start k).add (stop k))

end Vec

namespace Poly
open Vec

theorem curl {a : Family β₀ Space} (ha : Vec a) (k l : Params β₀ → ℕ) :
    Poly (fun p X => (markEdge p.β X (k p)).curl (a p X) ⬝ᵥ
      (markEdge p.β X (l p)).curl (a p X)) :=
  ((mid k).sub ha).cross (jump k) ((mid l).sub ha) (jump l)

theorem contact {c : Family β₀ ℝ} (hc : Poly c) (k l : Params β₀ → ℕ) :
    Poly (fun p X => (markEdge p.β X (k p)).contact (markEdge p.β X (l p))
      (polygonMean p.β X) p.N (c p X)) :=
  ((jump l).cross ((Vec.smul (hc.sub halfInvN) (jump k)).sub
    (Vec.smul invN ((start k).sub mean))) ((mid l).sub mean) (jump l)).neg

theorem increment : Poly (β₀ := β₀) (fun p X => incrementWeight p.m p.β X) :=
  ((stop (fun _ => 0)).inner (start Params.m)).sub
    ((start (fun _ => 0)).inner (stop Params.m))

theorem radial : Poly (β₀ := β₀) (fun p X => radialWeight p.m p.β X) :=
  ((const 1).add ((vertex (fun _ => 0)).inner (vertex Params.m))).mul
    (((vertex (fun _ => 0)).sub (vertex Params.m)).inner mean)

theorem productCurl : Poly (β₀ := β₀) (fun p X => curlProduct p.m p.β X) :=
  curl zero (fun _ => 0) Params.m

theorem leading : Poly (β₀ := β₀) (fun p X => leadingWeight p.m p.β X) :=
  ((((const (1/2)).sub fraction).half).mul (increment.add radial)).sub productCurl

theorem pair : Poly (β₀ := β₀) (fun p X => pairWeight p.m p.β X) :=
  (curl mean (fun _ => 0) Params.m).neg.add
    ((((const (1/2)).sub fraction).contact (fun _ => 0) Params.m).add
      (((const (1/2)).sub fraction).neg.contact Params.m (fun _ => 0))).half

theorem diagonal : Poly (β₀ := β₀) (fun p X =>
    (markEdge p.β X 0).curl (polygonMean p.β X) ⬝ᵥ
    (markEdge p.β X 0).curl (polygonMean p.β X)) :=
  curl mean (fun _ => 0) (fun _ => 0)

end Poly

/-- A continuous endpoint function need not have sup norm one. -/
theorem Tests.insert {N d : ℕ} {μ : Measure (Polygon N)} {φ : Polygon N → ℂ} {B : ℝ}
    (h : Tests μ φ (d+1) B) (k : Fin N) (A : C(Point,ℂ)) :
    Tests μ (fun X => A (X k) * φ X) d (‖A‖ * B) := by
  by_cases hz : A = 0
  · intro L _ _
    simp [hz]
  let a := ‖A‖⁻¹ • A
  have hn : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he (x : Point) : A x = (‖A‖:ℂ) * a x := by
    have hA : ‖A‖ • a = A := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) A
    exact (congrArg (fun f : C(Point,ℂ) => f x) hA.symm).trans Complex.real_smul
  intro L hL h₁
  have ht := h ((k,a)::L) (by simp [hL]) (by
    simpa only [List.forall_mem_cons] using And.intro hn h₁)
  have hx (X : Polygon N) : product L X * (A (X k) * φ X) =
      (‖A‖:ℂ) * (product ((k,a)::L) X * φ X) := by
    rw [he]
    change _ = _ * (a (X k) * product L X * φ X)
    ring
  simp_rw [hx]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

end Pendulum.Spherical.SparsePolynomial
