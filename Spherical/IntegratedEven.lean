module

public import Spherical.ZeroEndpoint
public import Spherical.Numerator

/-!
# Theorem S38.20. Integrated even walks at nonzero separation

The finite quantities are G_N and D_N* of S38.20, normalized at each
angle by the finite return mass. The limit uses the same weight ξ^q/Z₀
in both traces. The two limits are taken before forming the quotient.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Set
open scoped ComplexOrder

/-- The condition at the lower endpoint is needed only when it is zero. -/
def zeroAngleCondition (l q : ℝ) (ρ : ℝ → ℝ) : Prop :=
  l = 0 → ∃ p B : ℝ, -1 < p ∧ q < 5+4*p ∧ 0 < B ∧
    ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β| ≤ B * β^p

/-- The integrated, rescaled pair observable, including the diagonal. -/
def angularContact (N : ℕ) (l h : ℝ) (ρ : ℝ → ℝ) (e : Point) : ℂ :=
  ∫ β in Ioo l Real.pi, (ρ β:ℂ) * contactWindow N 1 h e β

/-- The integrated bulk observable, with distinct marks only. -/
def angularBulk (N : ℕ) (l h : ℝ) (ρ : ℝ → ℝ) : ℂ :=
  ∫ β in Ioo l Real.pi, (ρ β:ℂ) * physicalBulk N h β

/-- The continuum numerator in the order of integration of the paper.
The four contractions in each branch are expanded in vorticityNumerator_eq. -/
def rotorNumerator (q h : ℝ) : ℂ :=
  (1/8:ℂ) * ∫ x in Ioo (0:ℝ) 1, ((1/2:ℂ)-x) *
    ∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) / freeMass ξ *
      ((vorticityNumerator true x ξ h + vorticityNumerator false x ξ h)/2)

def rotorDenominator (q h : ℝ) := limitingBulk h (fun ξ => ξ^q)

def rotorCorrelation (q h : ℝ) := rotorNumerator q h / rotorDenominator q h

theorem rotorNumerator_eq {q h : ℝ} (hq : -1 < q) (hh : h ≠ 0) :
    (∫ ξ in Ioi (0:ℝ), (↑(ξ^q):ℂ) * limitingContactWindow 1 h ξ) = rotorNumerator q h := by
  rw [contact_density_order hq hh,rotorNumerator,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  unfold pairHeatTrace
  ring

/-- For the denominator alone, the exponent at π may be four units larger. -/
theorem integrated_bulk_zero {N : ℕ → ℕ} {a p q h B : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (ha : 0 < a) (hp : -1 < p) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo 0 Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hB : 0 < B) (hb : ∀ᶠ β in 𝓝[>] (0:ℝ), |ρ β| ≤ B * β^p)
    (hpow : q < 9+4*p) :
    Tendsto (fun n => (↑((N n:ℝ)^((q+1)/2) / a):ℂ) * angularBulk (N n) 0 h ρ)
      atTop (𝓝 (rotorDenominator q h)) :=
  (whole_angle_limit false north hN he ha hp hq hh hm hi ht hB hb hpow).2

/-- Both finite angular integrals exist for all sufficiently large even N.
Their scaled limits hold on the entire mark and scaled-angle intervals. -/
theorem integrated_even_walk {N : ℕ → ℕ} {l a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 ≤ l) (hr : l < Real.pi) (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo l Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hz : zeroAngleCondition l q ρ) (e : Point) :
    (∀ᶠ n in atTop,
      IntegrableOn (fun β => (ρ β:ℂ) * contactWindow (N n) 1 h e β) (Ioo l Real.pi) ∧
      IntegrableOn (fun β => (ρ β:ℂ) * physicalBulk (N n) h β) (Ioo l Real.pi)) ∧
    0 < rotorDenominator q h ∧
    Tendsto (fun n => ((↑((N n:ℝ)^((q+1)/2) / a):ℂ) * angularContact (N n) l h ρ e,
                       (↑((N n:ℝ)^((q+1)/2) / a):ℂ) * angularBulk (N n) l h ρ))
      atTop (𝓝 (rotorNumerator q h,rotorDenominator q h)) := by
  have hbulk : ∀ᶠ n in atTop,
      IntegrableOn (fun β => (ρ β:ℂ) * physicalBulk (N n) h β) (Ioo l Real.pi) := by
    filter_upwards [hN.eventually (eventually_ge_atTop 6),he] with n hn hev
    exact physicalBulk_integrable hn hev hl le_rfl h hi
  rw [← rotorNumerator_eq hq hh]
  have hpos := limitingBulk_pos hh hq
  rcases hl.eq_or_lt with h₀ | h₀
  · subst l
    obtain ⟨p,B,hp,hrange,hB,hb⟩ := hz rfl
    have hg := whole_angle_limit true e hN he ha hp hq hh hm hi ht hB hb hrange
    have hd := integrated_bulk_zero hN he ha hp hq hh hm hi ht hB hb (by linarith)
    exact ⟨hg.1.and hbulk,hpos,hg.2.prodMk_nhds hd⟩
  · have hg := physical_contact_integrable_limit hN he h₀ hr hq hh hm hi ht e
    have hd := physical_bulk_limit hN he h₀ hr ha hq hh hm hi ht
    exact ⟨hg.1.and hbulk,hpos,hg.2.2.prodMk_nhds hd⟩

theorem integrated_even_ratio {N : ℕ → ℕ} {l a q h : ℝ} {ρ : ℝ → ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n))
    (hl : 0 ≤ l) (hr : l < Real.pi) (ha : 0 < a) (hq : -1 < q) (hh : h ≠ 0)
    (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioo l Real.pi))
    (ht : Tendsto (fun δ : ℝ => ρ (Real.pi-δ) / (a * δ^q)) (𝓝[>] 0) (𝓝 1))
    (hz : zeroAngleCondition l q ρ) (e : Point) :
    (∀ᶠ n in atTop, angularBulk (N n) l h ρ ≠ 0) ∧
    Tendsto (fun n => angularContact (N n) l h ρ e / angularBulk (N n) l h ρ)
      atTop (𝓝 (rotorCorrelation q h)) := by
  obtain ⟨_,hp,hlim⟩ := integrated_even_walk hN he hl hr ha hq hh hm hi ht hz e
  have hn := hlim.snd_nhds.eventually (eventually_ne_nhds hp.ne')
  refine ⟨hn.mono fun _ hn => right_ne_zero_of_mul hn,
    (hlim.fst_nhds.div hlim.snd_nhds hp.ne').congr' ?_⟩
  filter_upwards [hn] with n hw
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)

end Pendulum.Spherical
