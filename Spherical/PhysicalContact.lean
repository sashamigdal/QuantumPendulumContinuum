module

public import Spherical.AllContact
public import Spherical.GaussianAngles
public import Spherical.IntegratedWindow

/-!
# The contact numerator and the bulk ratio at positive angular cutoff

All distinct marks enter with weight one. The finite numerator includes
the subtraction at the coinciding mark. Its limiting angular integral
is absolutely convergent for every q > −1 and every nonzero field.
Both numerator and denominator are integrated from the same fixed
positive angle to π.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Set
open scoped ComplexOrder

theorem physical_contact_integrable_limit {N : ℕ → ℕ} {β₀ a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 < β₀) (hr : β₀ < Real.pi) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo β₀ Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) (e : Point) :
    (∀ᶠ n in atTop, IntegrableOn (fun β => (ρ β:ℂ) * contactWindow (N n) 1 h e β)
      (Ioo β₀ Real.pi)) ∧
    IntegrableOn (fun ξ : ℝ => (↑(ξ^q:ℝ):ℂ) * limitingContactWindow 1 h ξ) (Ioi (0:ℝ)) ∧
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * contactWindow (N n) 1 h e β)
      atTop (𝓝 (∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ)) := by
  obtain ⟨C,c,hC,hc,hb⟩ := all_contact_decay hl hh
  refine gaussian_angle_limit (F := fun n => contactWindow (N n) 1 h e)
    hN hl hr hq hc hC hm hi ht ?_ ?_ (fun _ => all_contact_limit hN he hh e)
  · filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
    exact contactWindow_measurable hn hev 1 h e
  · filter_upwards [hN.eventually hb,he] with n hn hev
    exact hn hev e

/-- Power-law angular scaling of the full separated numerator. -/
theorem physical_contact_limit {N : ℕ → ℕ} {β₀ a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 < β₀) (hr : β₀ < Real.pi) (_ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo β₀ Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) (e : Point) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * contactWindow (N n) 1 h e β)
      atTop (𝓝 (∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ)) :=
  (physical_contact_integrable_limit hN he hl hr hq hh hm hi ht e).2.2

/-- The denominator is eventually nonzero. The quotient converges for
every choice of the physical axis e, with no mark or scaled-angle cutoff. -/
theorem physical_contact_ratio {N : ℕ → ℕ} {β₀ a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 < β₀) (hr : β₀ < Real.pi) (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo β₀ Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) (e : Point) :
    (∀ᶠ n in atTop, (∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * physicalBulk (N n) h β) ≠ 0) ∧
    Tendsto (fun n => (∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * contactWindow (N n) 1 h e β) /
        (∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * physicalBulk (N n) h β))
      atTop (𝓝 ((∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ) /
        limitingBulk h (fun ξ => ξ^q))) := by
  have hn := physical_contact_limit hN he hl hr ha hq hh hm hi ht e
  have hb := physical_bulk_limit hN he hl hr ha hq hh hm hi ht
  have hp := (limitingBulk_pos hh hq).ne'
  have hne := hb.eventually (eventually_ne_nhds hp)
  refine ⟨hne.mono fun _ hn => right_ne_zero_of_mul hn, (hn.div hb hp).congr' ?_⟩
  filter_upwards [hne] with n hw
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)

end Pendulum.Spherical
