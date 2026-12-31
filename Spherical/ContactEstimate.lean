module

public import Spherical.ContactError
public import Spherical.RadialDecay
public import Spherical.CurlEnvelope

/-!
# Combining the four contributions of a marked pair

Keep the signed integrals until after the increment and the radial
projection have been separated. The common majorant has a single
integrable inverse square root at either end of the mark interval.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

theorem pair_probability_norm {N m : ℕ} {β h : ℝ} (hb : 0 < β ∧ β < Real.pi)
    (hs : 6 ≤ N) (he : Even N) (e : Point) :
    ‖(vorticityValues N m β h e hb hs he).2‖ =
      (N:ℝ) * ‖weightedVertex m β h north hb hs (pairWeight m β)‖ /
        (closedPathMeasure β hb N hs).real Set.univ := by
  simp only [vorticityValues,closedPathProbability_integral,← closedPathMeasure_mass β hb N hs,
    norm_mul,Complex.norm_natCast,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg,← mul_div_assoc]
  rw [← paired_vertex_axis m β h e hb hs]
  rfl

theorem contact_fine {N m : ℕ} {δ h I i R r P p D d : ℝ}
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N)
    (he : Even N) (hm : 0 < m) (hn : m < N) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (hI : 0 < I) (hR : 0 < R) (hP : 0 < P) (hD : 0 < D)
    (hi : d ≤ i) (hr : d ≤ r) (hp : d ≤ p)
    (e : Point)
    (hinc : (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (incrementWeight m (Real.pi-δ))‖ ≤
      I * Real.exp (-i*(N*δ^2)) * markMajorant ((m:ℝ)/N) *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ)
    (hrad : (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (radialWeight m (Real.pi-δ))‖ ≤
      R * Real.exp (-r*(N*δ^2)) * (1+N*δ^2)^2 *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ)
    (hcurl : 5 ≤ m → 5 ≤ N-m →
      (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (curlProduct m (Real.pi-δ))‖ ≤
      P * Real.exp (-p*(N*δ^2)) * markMajorant ((m:ℝ)/N) *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ)
    (herr :
      (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (pairWeight m (Real.pi-δ)) -
        weightedVertex m (Real.pi-δ) h north hb hs (leadingWeight m (Real.pi-δ))‖ ≤
      D * (Real.sqrt N)⁻¹ * (1+N*δ^2)^3 *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ) :
    ‖(vorticityValues N m (Real.pi-δ) h e hb hs he).2‖ ≤
      (D+(I+R)+(P+16)) * (Real.exp (-d*(N*δ^2)) + (Real.sqrt N)⁻¹) *
      (1+N*δ^2)^3 * markMajorant ((m:ℝ)/N) := by
  let β := Real.pi-δ
  let W := (closedPathMeasure β hb N hs).real Set.univ
  let H := markMajorant ((m:ℝ)/N)
  let t := (N:ℝ)*δ^2
  let F := Real.exp (-d*t)+(Real.sqrt N)⁻¹
  let M := F*(1+t)^3*H*W
  let V := weightedVertex m β h north hb hs
  have ht : 0 ≤ t := by unfold t; positivity
  have hF : 0 < F := by unfold F; positivity
  have hH : 1 ≤ H := markMajorant_one _
  have hH' := zero_lt_one.trans_le hH
  have hW : 0 < W := zero_lt_one.trans_le (loop_mass_one hb hs he)
  have hM : 0 < M := by unfold M; positivity
  have hT : 1 ≤ (1+t)^3 := one_le_pow₀ (by linarith)
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hE {a : ℝ} (ha : d ≤ a) : Real.exp (-a*t) ≤ F :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) ht)).trans
      (le_add_of_nonneg_right (by positivity))
  have hS : (Real.sqrt N)⁻¹ ≤ F := le_add_of_nonneg_left (Real.exp_pos _).le
  have step {a A : ℝ} (ha : d ≤ a) (hA : 0 < A) :
      A * Real.exp (-a*t) * H * W ≤ A*M := by
    calc
      _ = A * (Real.exp (-a*t) * 1 * H * W) := by ring
      _ ≤ A * (F * (1+t)^3 * H * W) := by gcongr; exact hE ha
  have h₁ := hinc.trans (step hi hI)
  have h₂ : (N:ℝ) * ‖V (radialWeight m β)‖ ≤ R*M := by
    refine hrad.trans ?_
    calc
      _ = R * (Real.exp (-r*t) * (1+t)^2 * 1 * W) := by unfold W t β; ring
      _ ≤ R * (F * (1+t)^3 * H * W) := by gcongr <;> first | exact hE hr | linarith
  have h₃ : (N:ℝ) * ‖V (curlProduct m β)‖ ≤ (P+16)*M := by
    by_cases ha : 5 ≤ m ∧ 5 ≤ N-m
    · exact (hcurl ha.1 ha.2).trans ((step hp hP).trans (by gcongr; linarith))
    · refine (curl_end_error hb hs h hm hn (by omega) hd hu).trans ?_
      calc
        _ = 16 * ((Real.sqrt N)⁻¹ * (1+t)^3 * H * W) := by unfold W H t β; ring
        _ ≤ (P+16) * (F * (1+t)^3 * H * W) := by gcongr; linarith
  have h₄ : (N:ℝ) * ‖V (pairWeight m β) - V (leadingWeight m β)‖ ≤ D*M := by
    refine herr.trans ?_
    calc
      _ = D * ((Real.sqrt N)⁻¹ * (1+t)^3 * 1 * W) := by unfold W t β; ring
      _ ≤ D * (F * (1+t)^3 * H * W) := by gcongr
  have hk : |(1/2-(m:ℝ)/N)/2| ≤ 1 := by
    have ha : (m:ℝ)/N < 1 := (div_lt_one hn').mpr (by exact_mod_cast hn)
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (m:ℝ)/N by positivity]
  have h₅ : ‖V (leadingWeight m β)‖ ≤ ‖V (incrementWeight m β)‖ +
      ‖V (radialWeight m β)‖ + ‖V (curlProduct m β)‖ := by
    unfold V
    rw [leading_integral]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans (norm_add_le _ _)
  rw [pair_probability_norm,div_le_iff₀ hW]
  have h' := norm_add_le (V (pairWeight m β) - V (leadingWeight m β)) (V (leadingWeight m β))
  rw [sub_add_cancel] at h'
  refine (mul_le_mul_of_nonneg_left (h'.trans (add_le_add le_rfl h₅)) hn'.le).trans ?_
  simp only [mul_add (N:ℝ)]
  refine (add_le_add h₄ (add_le_add (add_le_add h₁ h₂) h₃)).trans_eq ?_
  unfold M F H t W β
  ring

end Pendulum.Spherical
