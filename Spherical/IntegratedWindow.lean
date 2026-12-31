module

public import Spherical.AngleWindow
public import Spherical.ContactMeasurable
public import Spherical.ContactWindow
public import Spherical.BulkPositive

/-!
# Angular integration of the separated two-vorticity observable

The mark weight is continuous with support inside (0,1) and the
scaled angle is restricted to a compact positive interval. The
coincident term is subtracted with its original coefficient.
The denominator in the ratio theorem uses the entire angle range
above the fixed physical cutoff.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology MeasureTheory Set
open scoped ComplexOrder

theorem contactWindow_measurable {N : ℕ} (hs : 6 ≤ N) (he : Even N)
    (w : C(ℝ,ℂ)) (h : ℝ) (e : Point) :
    Measurable (fun β : Ioo (0:ℝ) Real.pi => contactWindow N w h e β) := by
  have hx (β : Ioo (0:ℝ) Real.pi) := contactWindow_eq w h e β.property hs he
  simp only [hx]
  refine Measurable.sub (Measurable.div_const (Finset.measurable_fun_sum _ ?_) _)
    (diagonalContact_measurable hs he h e)
  exact fun m _ => measurable_const.mul (vorticityValues_measurable hs he m h e)

theorem physical_contact_window_limit {N : ℕ → ℕ} {l u a q c d : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (w : C(ℝ,ℂ)) (h : ℝ) (e : Point) (hc : 0 < c) (hd : d < 1)
    (hw : ∀ x, x ∉ Icc c d → w x = 0) (hl : 0 < l) (hu : l ≤ u) (hm : Measurable ρ)
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) *
      ∫ β in Ioo (Real.pi-u/Real.sqrt (N n)) (Real.pi-l/Real.sqrt (N n)),
        (ρ β:ℂ) * contactWindow (N n) w h e β)
      atTop (𝓝 (∫ ξ in Ioo l u, (↑(ξ^q):ℂ) * limitingContactWindow w h ξ)) := by
  obtain ⟨C,_,hb⟩ := contactWindow_bound (u := u) w h e hc hd hw hl
  refine angular_window_limit (F := fun n => contactWindow (N n) w h e) hN hl hu hm ht ?_
    (hN.eventually hb) (fun ξ hξ => contactWindow_limit hN he w h e hc hd hw (hl.trans hξ.1))
  filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
  exact contactWindow_measurable hn hev w h e

theorem physical_contact_window_ratio {N : ℕ → ℕ} {l u a q c d β₀ h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (w : C(ℝ,ℂ)) (e : Point) (hc : 0 < c) (hd : d < 1)
    (hw : ∀ x, x ∉ Icc c d → w x = 0) (hl : 0 < l) (hu : l ≤ u)
    (h₀ : 0 < β₀) (hπ : β₀ < Real.pi) (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo β₀ Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1)) :
    (∀ᶠ n in atTop, (∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * physicalBulk (N n) h β) ≠ 0) ∧
    Tendsto (fun n => (∫ β in Ioo (Real.pi-u/Real.sqrt (N n)) (Real.pi-l/Real.sqrt (N n)),
        (ρ β:ℂ) * contactWindow (N n) w h e β) /
        (∫ β in Ioo β₀ Real.pi, (ρ β:ℂ) * physicalBulk (N n) h β))
      atTop (𝓝 ((∫ ξ in Ioo l u, (↑(ξ^q):ℂ) * limitingContactWindow w h ξ) /
        limitingBulk h (fun ξ => ξ^q))) := by
  have hn := physical_contact_window_limit hN he w h e hc hd hw hl hu hm ht
  have hb := physical_bulk_limit hN he h₀ hπ ha hq hh hm hi ht
  have hp := (limitingBulk_pos hh hq).ne'
  have hne := hb.eventually (eventually_ne_nhds hp)
  refine ⟨hne.mono fun _ hn => right_ne_zero_of_mul hn, (hn.div hb hp).congr' ?_⟩
  filter_upwards [hne] with n hw'
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw')

end Pendulum.Spherical
