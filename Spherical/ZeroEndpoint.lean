module

public import Spherical.EndpointDecay
public import Spherical.TinyAngles
public import Spherical.FastSuppression
public import Spherical.ContactDensity

/-!
# Integrating right down to zero turning angle

The growth bound suffices on (0,N^(−R)) for R large enough.
The angular cap estimate controls the next interval, up to N^(−2+2ε).
Above this point the block contraction beats every power of N.
The two powers saved in the bulk give its wider admissible range.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory

theorem join_integrable {d : ℝ} (hd : 0 < d) (hl : d < Real.pi) {f : ℝ → ℂ}
    (hs : IntegrableOn f (Ioo 0 d)) (hb : IntegrableOn f (Ioo d Real.pi)) :
    IntegrableOn f (Ioo 0 Real.pi) := by
  have h {x y : ℝ} (hxy : x ≤ y) : IntervalIntegrable f volume x y ↔ IntegrableOn f (Ioo x y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).trans integrableOn_Ioc_iff_integrableOn_Ioo
  exact (h Real.pi_pos.le).mp (((h hd.le).mpr hs).trans ((h hl.le).mpr hb))

private theorem choose_scale {p q t : ℝ} (hp : -1 < p)
    (ht : (q+1)/2 + t < 2*(p+1)) :
    ∃ ε R : ℝ, 0 < ε ∧ ε < 1 ∧ (q+1)/2 + (t+4*ε) < (2-2*ε)*(p+1) ∧
      2 ≤ R ∧ (q+1)/2 + 2 < R*(p+1) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (q+1)/2 + (t+4*ε) < (2-2*ε)*(p+1) := by
    have hf : Continuous (fun ε : ℝ => (q+1)/2 + (t+4*ε)) := by fun_prop
    have hg : Continuous (fun ε : ℝ => (2-2*ε)*(p+1)) := by fun_prop
    exact ((hf.continuousWithinAt (x := 0) (s := Ioi 0)).eventually_lt
      (hg.continuousWithinAt (x := 0) (s := Ioi 0)) (by simpa using ht))
  obtain ⟨ε,hε,he⟩ := (h.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨R,hR⟩ := exists_gt (max 2 (((q+1)/2+2)/(p+1)))
  exact ⟨ε,R,he.1,he.2,hε,((le_max_left _ _).trans hR.le),
    (div_lt_iff₀ (by linarith : 0 < p+1)).mp ((le_max_right _ _).trans_lt hR)⟩

private theorem zero_piece {N : ℕ → ℕ} {d a p q h B : ℝ} {ρ : ℝ → ℝ}
    (contact : Bool) (e : Point)
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hd : 0 < d) (hd' : d ≤ Real.pi/4) (ha : 0 < a) (hp : -1 < p) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (hB : 0 < B) (hb : ∀ β ∈ Ioo (0:ℝ) d, |ρ β| ≤ B*β^p)
    (hq : q < (if contact then 5 else 9)+4*p) :
    (∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * walkIntegrand contact (N n) h e β)
      (Ioo 0 d)) ∧
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo 0 d, (ρ β:ℂ) * walkIntegrand contact (N n) h e β) atTop (𝓝 0) := by
  let t : ℝ := if contact then -1 else -3
  have ht : (q+1)/2+t < 2*(p+1) := by
    cases contact <;> simp only [t,Bool.false_eq_true,ite_false,ite_true] at hq ⊢ <;> linarith
  obtain ⟨ε,R,hε,hε',hg,hR,hR'⟩ := choose_scale hp ht
  obtain ⟨U,hU,hu⟩ := walk_growth contact h e
  obtain ⟨V,hV,hv⟩ := tiny_walk_bounds hε hε' hR hh
  obtain ⟨W,c,hW,hc,hw⟩ := walk_fast contact hh e
  let C := max U (max V W)
  have hC : 0 < C := by unfold C; positivity
  have hsub : Ioo (0:ℝ) d ⊆ Ioo 0 (Real.pi/4) := Ioo_subset_Ioo le_rfl hd'
  refine fast_small_suppression (F := fun n => walkIntegrand contact (N n) h e)
    hN hd ha hp hε hε' hg hR hR' hc hB hC ?_ hb ?_ ?_ ?_
  · filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
    exact walk_measurable contact h e hn hev (by linarith) hm hi
  · filter_upwards [hN.eventually hu,he] with n hn hev
    exact fun β hβ => (hn hev β (hsub hβ)).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _))
  · filter_upwards [hN.eventually hv,he] with n hn hev
    intro β hβ hl hr
    have h := hn hev β (hsub hβ) hl hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show V ≤ C from (le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    cases contact
    · exact h.2
    · exact h.1 e
  · filter_upwards [hN.eventually hw,he] with n hn hev
    intro β hβ _
    refine (hn hev β (hsub hβ)).trans ?_
    have h : W ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    gcongr

/-- The integrated pair numerator with its finite diagonal subtraction,
and the integrated bulk, on the whole angular interval. -/
theorem whole_angle_limit {N : ℕ → ℕ} {a p q h B : ℝ} {ρ : ℝ → ℝ}
    (contact : Bool) (e : Point)
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hp : -1 < p) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hB : 0 < B) (hb : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β| ≤ B * β^p)
    (hpow : q < (if contact then 5 else 9)+4*p) :
    (∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * walkIntegrand contact (N n) h e β)
      (Ioo 0 Real.pi)) ∧
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo 0 Real.pi, (ρ β:ℂ) * walkIntegrand contact (N n) h e β)
      atTop (𝓝 (if contact then ∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ
        else limitingBulk h (fun ξ => ξ^q))) := by
  obtain ⟨u,hu,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  change 0 < u at hu
  let d := min u (Real.pi/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ Real.pi/4 := min_le_right _ _
  have hl : d < Real.pi := by linarith
  let F (n : ℕ) (β : ℝ) := (ρ β:ℂ) * walkIntegrand contact (N n) h e β
  obtain ⟨hi₀,h₀⟩ := zero_piece (q := q) contact e hN he hd hd' ha hp hh hm hi hB
    (fun _ hβ => hb' ⟨hβ.1,hβ.2.le.trans (min_le_left _ _)⟩) hpow
  have hi' := hi.mono_set (Ioo_subset_Ioo hd.le le_rfl)
  have h₁ : (∀ᶠ n in atTop, IntegrableOn (F n) (Ioo d Real.pi)) ∧
      Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) * ∫ β in Ioo d Real.pi, F n β)
        atTop (𝓝 (if contact then ∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ
          else limitingBulk h (fun ξ => ξ^q))) := by
    cases contact
    · refine ⟨?_,physical_bulk_limit hN he hd hl ha hq hh hm hi' ht⟩
      filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
      exact physicalBulk_integrable hn hev hd.le le_rfl h hi'
    · have h' := physical_contact_integrable_limit hN he hd hl hq hh hm hi' ht e
      exact ⟨h'.1,h'.2.2⟩
  have hfin : ∀ᶠ n in atTop, IntegrableOn (F n) (Ioo 0 Real.pi) := by
    filter_upwards [hi₀,h₁.1] with n ha' hb''
    exact join_integrable hd hl ha' hb''
  have hsum := h₀.add h₁.2
  rw [zero_add] at hsum
  refine ⟨hfin,hsum.congr' ?_⟩
  filter_upwards [hfin] with n hfn
  change _ = _ * ∫ β in Ioo 0 Real.pi, F n β
  rw [split_angle hd.le hl.le hfn,mul_add]

end Pendulum.Spherical
