module

public import Spherical.ContactDecay
public import Spherical.ContactGeometry
public import Spherical.VectorResponse

/-!
# Decay of the radial mean term

Use a common real tilt of size t exp(-c N δ² / 2). The two tilted
integrals then control the first difference with exponential decay.
The second moment estimate bounds the cost of replacing that difference
by a derivative. The mean insertion contributes exactly the reciprocal
length needed to cancel the external factor N.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

private theorem radial_difference {f : ℂ → ℂ} {B t K E P M : ℝ}
    (ht : 0 < t) (hE : 0 < E) (hu : E ≤ 1) (hP : 1 ≤ P) (hM : 1 ≤ M) (hB : 0 < B)
    (hf : ∀ z : ℝ, |z| ≤ t → ‖f z‖ ≤ B * E^2 * M)
    (hr : ∀ z : ℝ, ‖f z - f 0 - (z:ℂ) * deriv f 0‖ ≤ K * z^2 * P^2 * M) :
    ‖deriv f 0‖ ≤ (2*B/t + K*t) * E * P^2 * M := by
  let z := t * E
  have hz : 0 < z := mul_pos ht hE
  have h₁ := hf z (by rw [abs_of_pos hz]; exact mul_le_of_le_one_right ht.le hu)
  have h₀ := hf 0 (by rw [abs_zero]; exact ht.le)
  rw [Complex.ofReal_zero] at h₀
  have hm : 0 < M := by linarith
  have h₂ : B * E^2 * M ≤ B * E^2 * M * P^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  apply (mul_le_mul_iff_right₀ hz).mp
  calc
    _ = ‖f z - f 0 - (f z - f 0 - (z:ℂ) * deriv f 0)‖ := by
      rw [sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
    _ ≤ (B * E^2 * M * P^2 + B * E^2 * M * P^2) + K * z^2 * P^2 * M :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (h₁.trans h₂) (h₀.trans h₂))) (hr z))
    _ = _ := by unfold z; field_simp; ring

private theorem radial_source_bound {N : ℕ} {β z B : ℝ}
    (hb : 0 < β ∧ β < Real.pi) (hs : 6 ≤ N) (he : Even N)
    (F : C(Polygon N,ℂ)) (e : Point)
    (hf : ‖∫ X, F X * Complex.exp (Complex.I * ↑(z * directionSum N e X))
      ∂closedPathProbability β hb N hs he‖ ≤ B) :
    ‖sourceIntegral β hb N hs F e z‖ ≤ B * (closedPathMeasure β hb N hs).real Set.univ := by
  rw [closedPathProbability_integral,norm_div,← closedPathMeasure_mass β hb N hs,Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg] at hf
  have h := (div_le_iff₀ (zero_lt_one.trans_le (loop_mass_one hb hs he))).mp hf
  have eq (X : Polygon N) : Complex.exp ((z:ℂ) * (Complex.I * ↑(directionSum N e X))) * F X =
      F X * Complex.exp (Complex.I * ↑(z * directionSum N e X)) := by
    rw [Complex.ofReal_mul,mul_left_comm,mul_comm]
  simpa only [sourceIntegral,eq] using h

private theorem radial_endpoint_bound {N m : ℕ} {δ h C c K : ℝ}
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N) (he : Even N)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hh : h ≠ 0) (hC : 0 < C) (hc : 0 < c)
    (j : Fin 3) (A F : C(Point,ℂ)) (hA : ‖A‖ ≤ 2) (hF : ‖F‖ ≤ 2)
    (hD : ∀ z : ℝ, |z| ≤ |h|/4 →
      ‖∫ X, endpointObservable N m (Real.pi-δ) h A F X *
        Complex.exp (Complex.I * ↑(z * directionSum N (cartesian j) X))
        ∂closedPathProbability (Real.pi-δ) hb N hs he‖ ≤
        ‖A‖ * ‖F‖ * (C * Real.exp (-c*(N*δ^2))))
    (hK : (∫ X, (directionSum N (cartesian j) X)^2
      ∂closedPathMeasure (Real.pi-δ) hb N hs) ≤ K*(1+N*δ^2)^2) :
    ‖(N:ℂ) * ∫ X, meanIntegrand m (Real.pi-δ) h j A F X
      ∂closedPathMeasure (Real.pi-δ) hb N hs‖ ≤
      (2*(4*C)/(|h|/4) + 12*K*(|h|/4)) * Real.exp (-(c/2)*(N*δ^2)) * (1+N*δ^2)^2 *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  let β := Real.pi-δ
  let G := endpointObservable N m β h A F
  let e := cartesian j
  let M := (closedPathMeasure β hb N hs).real Set.univ
  let E := Real.exp (-(c/2)*(N*δ^2))
  have hM : 1 ≤ M := loop_mass_one hb hs he
  have hAF : ‖A‖ * ‖F‖ ≤ 4 :=
    (mul_le_mul hA hF (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hG : ‖G‖ ≤ 4 := (endpointObservable_bound _ _ _ _ _ _).trans hAF
  have ht : 0 < |h| / 4 := by positivity
  have hE : 0 < E := Real.exp_pos _
  have hu' : E ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hE₂ : E^2 = Real.exp (-c*(N*δ^2)) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hp : 1 ≤ 1 + (N:ℝ)*δ^2 := by simp; positivity
  have hf (z : ℝ) (hz : |z| ≤ |h|/4) :
      ‖sourceIntegral β hb N hs G e z‖ ≤ (4*C) * E^2 * M := by
    refine radial_source_bound hb hs he G e ((hD z hz).trans ?_)
    rw [hE₂,mul_assoc 4]
    gcongr
  have hr (z : ℝ) :
      ‖sourceIntegral β hb N hs G e z - sourceIntegral β hb N hs G e 0 -
        (z:ℂ) * deriv (sourceIntegral β hb N hs G e) 0‖ ≤
        12*K * z^2 * (1+N*δ^2)^2 * M := by
    refine (source_remainder hb hs G e z).trans ?_
    have hi : 0 ≤ ∫ X, (directionSum N e X)^2 ∂closedPathMeasure β hb N hs :=
      integral_nonneg (fun _ => sq_nonneg _)
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hG
      (by positivity : 0 ≤ 3*z^2)) hK hi (by positivity)
    exact h₁.trans ((le_mul_of_one_le_right (mul_nonneg
      (by positivity : 0 ≤ 3*z^2*4) (hi.trans hK)) hM).trans_eq (by ring))
  have hdif := radial_difference ht hE hu' hp hM (by positivity) hf hr
  unfold meanIntegrand
  rw [axisMean_source,norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast (show N ≠ 0 by omega) : (N:ℝ) ≠ 0)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (contact_geometry hd hu).1).trans hdif


private theorem projection_bound (i j : Fin 3) : ‖projectionEntry i j‖ ≤ 2 := by
  have h₁ : ‖(if i=j then 1 else 0 : C(Point,ℂ))‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro x
    split <;> simp
  have h₂ : ‖component i * component j‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (SparsePolynomial.Poly.comp_norm j)).trans (SparsePolynomial.Poly.comp_norm i))
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

theorem radial_envelope {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {m : ℕ} {δ : ℝ} (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N),
        Even N → 0 < m → m < N → 0 < δ → δ ≤ 1/4 →
        (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (radialWeight m (Real.pi-δ))‖ ≤
          C * Real.exp (-c*(N*δ^2)) * (1+N*δ^2)^2 *
            (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  obtain ⟨C,c,hC,hc,H⟩ := endpointObservable_decay (by norm_num : (0:ℝ) < 1) hh
  obtain ⟨K,hK,HK⟩ := directionSum_sq_global
  let B := 2*(4*C)/(|h|/4) + 12*K*(|h|/4)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨18*B,c/2,by positivity,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 32] with N hN h32
  intro m δ hb hs he hm hn hd hu
  have hl : 1 ≤ Real.pi - δ := by linarith [Real.two_le_pi]
  have hD := hN he hs m _ hb hl hm hn
  rw [sub_sub_cancel] at hD
  have hδ : 0 < δ ∧ δ < Real.pi := ⟨hd,by linarith [hb.1]⟩
  have hsq := HK hs hδ h32 he (by linarith [Real.two_le_pi])
  let T := B * Real.exp (-(c/2)*(N*δ^2)) * (1+N*δ^2)^2 *
    (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ
  have ht (j : Fin 3) (A F : C(Point,ℂ)) (hA : ‖A‖ ≤ 2) (hF : ‖F‖ ≤ 2) :
      ‖(N:ℂ) * ∫ X, meanIntegrand m (Real.pi-δ) h j A F X
        ∂closedPathMeasure (Real.pi-δ) hb N hs‖ ≤ T :=
    radial_endpoint_bound hb hs he hd hu hh hC hc j A F hA hF
      (fun z hz => hD j z hz A F) (hsq _)
  have ha (i : Fin 3) : ‖component i‖ ≤ 2 :=
    (SparsePolynomial.Poly.comp_norm i).trans (by norm_num)
  rw [← Complex.norm_natCast,← norm_mul,radial_integral]
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (T + T) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (norm_sub_le _ _).trans (add_le_add
        (ht j _ _ (ha i) (projection_bound i j))
        (ht j _ _ (projection_bound i j) (ha i)))
    _ = _ := by simp [T]; ring

end Pendulum.Spherical
