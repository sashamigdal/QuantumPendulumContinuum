module

public import Spherical.ContactGeometry
public import Spherical.IncrementTrace

/-!
# Quantitative contact remainder and combination of the estimates

After scaling by N, the discarded part is at most a polynomial in
the diffusion time divided by √N. For the full contact, the estimate
from one untouched stretch allows a loss of N, with exponential decay.
Taking the smaller estimate gives a Gaussian bound with no loss in N.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology

theorem time_cubic {t : ℝ} (ht : 0 ≤ t) : (1+t)^2 ≤ (1+t)^3 :=
  pow_le_pow_right₀ (by linarith) (by decide)

theorem time_le_cubic {t : ℝ} (ht : 0 ≤ t) : t ≤ (1+t)^3 :=
  le_trans (by nlinarith : t ≤ (1+t)^2) (time_cubic ht)

private theorem scale_mesh {n δ : ℝ} (hn : 1 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/4) :
    contactScale (Real.pi-δ) + 1/n ≤ 3 * (Real.sqrt n)⁻¹ * (1+n*δ^2) := by
  have hp : 0 < n := by linarith
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
  have hs : Real.sqrt n / n ≤ 1 := by
    rw [div_le_iff₀ hp]
    nlinarith [Real.sq_sqrt hp.le]
  have h : Real.sqrt n * δ ≤ 1+n*δ^2 := by
    nlinarith [sq_nonneg (Real.sqrt n*δ-1),congrArg (fun x => x*δ^2) (Real.sq_sqrt hp.le)]
  refine (add_le_add_left (contact_geometry hd hu).2 (1/n)).trans ?_
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [show Real.sqrt n * (3 * (Real.sqrt n)⁻¹ * (1+n*δ^2)) = 3*(1+n*δ^2) by field_simp,
    mul_add,mul_one_div]
  linarith [show 0 ≤ n*δ^2 by positivity]

theorem contact_mesh_error :
    ∃ D : ℝ, 0 < D ∧ ∀ {N m : ℕ} {δ : ℝ}
      (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N) (h : ℝ),
      32 ≤ N → Even N → m ≤ N → 0 < δ → δ ≤ 1/4 →
      (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (pairWeight m (Real.pi-δ)) -
        weightedVertex m (Real.pi-δ) h north hb hs (leadingWeight m (Real.pi-δ))‖ ≤
      D * (Real.sqrt N)⁻¹ * (1+N*δ^2)^3 *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  obtain ⟨K,hK,hg⟩ := polygonMean_sq_global
  refine ⟨48*(1+K),by positivity,?_⟩
  intro N m δ hb hs h hN he hm hd hu
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hv : δ ≤ Real.pi/4 := by linarith [Real.two_le_pi]
  have hM := hg hs ⟨hd,by linarith [Real.pi_pos]⟩ hN he hv
  let μ := closedPathMeasure (Real.pi-δ) hb N hs
  let W := μ.real Set.univ
  let T := 1+N*δ^2
  have hw : 1 ≤ W := loop_mass_one hb hs he
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have h₁ : (N:ℝ)^2 * (∫ X, ‖polygonMean (Real.pi-δ) X‖^2 ∂μ) ≤ K*T^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<N^2)).mp hM
  have h₂ : W + (N:ℝ)^2 * (∫ X, ‖polygonMean (Real.pi-δ) X‖^2 ∂μ) ≤ (1+K)*T^2*W := by
    rw [add_mul,one_mul,add_mul]
    exact add_le_add (le_mul_of_one_le_left (by linarith) (one_le_pow₀ ht))
      (h₁.trans (le_mul_of_one_le_right (by positivity) hw))
  have hc : contactScale (Real.pi-δ) ≤ 1 := (contact_geometry hd hu).2.trans (by linarith)
  have h₃ := contact_integral_bound hb hs hm hc h north
  rw [norm_mul,Complex.norm_natCast] at h₃
  have hw' : 0 ≤ W := zero_le_one.trans hw
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hm' : 0 ≤ ∫ X, ‖polygonMean (Real.pi-δ) X‖^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  refine h₃.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (scale_mesh hn hd hu)
    (by norm_num : (0:ℝ) ≤ 16)) h₂ (add_nonneg hw' (by positivity)) (by positivity)).trans_eq ?_)
  unfold T W μ
  ring

/-- The short-mark majorant also absorbs the few sites where a
five-step trace splitting is unavailable. -/
theorem curl_end_error {N m : ℕ} {δ : ℝ}
    (hb : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi) (hs : 6 ≤ N) (h : ℝ)
    (hm : 0 < m) (hn : m < N) (he : m < 5 ∨ N < m+5) (hd : 0 < δ) (hu : δ ≤ 1/4) :
    (N:ℝ) * ‖weightedVertex m (Real.pi-δ) h north hb hs (curlProduct m (Real.pi-δ))‖ ≤
      16*(Real.sqrt N)⁻¹ * (1+N*δ^2)^3 * markMajorant ((m:ℝ)/N) *
        (closedPathMeasure (Real.pi-δ) hb N hs).real Set.univ := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (curl_geometric hd hu hb hs h).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have hh := end_mark hm hn he
  have hx : (1:ℝ) ≤ (Real.sqrt N)⁻¹ * (2*markMajorant ((m:ℝ)/N)) := by
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    exact hh
  have ht : 0 ≤ (N:ℝ)*δ^2 := by positivity
  refine (mul_le_mul_of_nonneg_left (time_le_cubic ht) (by norm_num : (0:ℝ) ≤ 8)).trans
    ((le_mul_of_one_le_right (by positivity) hx).trans_eq ?_)
  ring

theorem contact_combine {n t H v B b D d : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (hH : 1 ≤ H)
    (hB : 0 < B) (hb : 0 < b) (hD : 0 < D) (hd : 0 < d) (hdb : d ≤ b/4)
    (crude : v ≤ n * (B * Real.exp (-b*t)))
    (fine : 16*t < n → v ≤ D * (Real.exp (-d*t) + (Real.sqrt n)⁻¹) * (1+t)^3 * H) :
    v ≤ (16*B+2*D) * ((1+t)^3 * Real.exp (-d*t)) * H := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have ht' : 1 ≤ (1+t)^3 := one_le_pow₀ (by linarith)
  rcases le_or_gt n (16*t) with h | h
  · refine crude.trans ?_
    calc
      _ ≤ 16*(1+t)^3 * (B * Real.exp (-d*t)) := by
        gcongr
        · exact h.trans (by gcongr; exact time_le_cubic ht)
        · linarith
      _ = 16*B * ((1+t)^3 * Real.exp (-d*t)) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  rcases le_or_gt (Real.sqrt n) (Real.exp (d*t)) with hx | hx
  · have hv : n * Real.exp (-b*t) ≤ Real.exp (-d*t) := by
      have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rw [Real.sq_sqrt hn.le,sq,← Real.exp_add] at h₁
      refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith
    refine crude.trans ?_
    calc
      _ = B * (1 * (n * Real.exp (-b*t))) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  · have hi : (Real.sqrt n)⁻¹ ≤ Real.exp (-d*t) := by
      rw [neg_mul,Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hx.le
    refine (fine h).trans ?_
    calc
      _ ≤ D * (Real.exp (-d*t)+Real.exp (-d*t)) * (1+t)^3 * H := by gcongr
      _ = 2*D * ((1+t)^3 * Real.exp (-d*t)) * H := by ring
      _ ≤ _ := by gcongr; linarith

end Pendulum.Spherical
