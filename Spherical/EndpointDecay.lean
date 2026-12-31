module

public import Spherical.FastSparseArc
public import Spherical.FastBlock
public import Spherical.ContactGrowth
public import Spherical.PhysicalContact

/-!
# The two angular integrands near zero

The longer arc has a field b with |h| ≤ β |b| ≤ π |h|.
The block estimate therefore applies with constants independent of
the mark separation. For the very smallest angles we also record a
bound with no inverse powers of β.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory

theorem fast_walk_decay {h : ℝ} (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β ∈ Ioo (0:ℝ) (Real.pi/4),
        (∀ e : Point, ‖contactWindow N 1 h e β‖ ≤
          C * (N:ℝ) * (β^4)⁻¹ * Real.exp (-c*(N*Real.sqrt β))) ∧
        ‖physicalBulk N h β‖ ≤ C * Real.exp (-c*(N*Real.sqrt β)) := by
  obtain ⟨M,r,hM,hr,hpow⟩ := fast_block_decay (abs_pos.mpr hh)
    (mul_pos Real.pi_pos (abs_pos.mpr hh))
  have harc : SparseArcTest (Ioo 0 (Real.pi/4)) Real.sqrt (fastField h) := fast_sparse_arc_of_bound (h := h) hM hr
    (fun hd hu hfield => hpow hd hu hfield.1 hfield.2)
  obtain ⟨C,c,hC,hc,hg⟩ := fast_contact_of_arc harc
  obtain ⟨D,d,hD,hd,hz⟩ := fast_bulk_of_arc harc
  refine ⟨max C D,min c d,by positivity,by positivity,?_⟩
  filter_upwards [hg,hz] with N hn hn'
  intro he β hb
  constructor
  · intro e
    refine (hn he e β hb).trans ?_
    gcongr <;> simp
  · refine (hn' he β hb).trans ?_
    gcongr <;> simp

def walkIntegrand (contact : Bool) (N : ℕ) (h : ℝ) (e : Point) (β : ℝ) : ℂ :=
  if contact then contactWindow N 1 h e β else physicalBulk N h β

theorem walk_growth (contact : Bool) (h : ℝ) (e : Point) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β ∈ Ioo (0:ℝ) (Real.pi/4), ‖walkIntegrand contact N h e β‖ ≤ C * (N:ℝ)^2 := by
  cases contact
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop 6] with N hs
    intro he β hβ
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp : (0:ℝ) < N := zero_lt_one.trans_le hn
    have hb : 0 < β ∧ β < Real.pi := ⟨hβ.1,by linarith [hβ.2,Real.pi_pos]⟩
    change ‖physicalBulk N h β‖ ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_le_pow₀ hn (n := 2)) zero_le_one)
    rw [physicalBulk,norm_div,Complex.norm_natCast,div_le_iff₀ hp,one_mul,one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_)
    · intro m hm
      obtain ⟨hm,hm'⟩ := Finset.mem_Ico.mp hm
      exact midpointWalk_ratio_bound _ _ _ _ hb hs he hm hm'
    · rw [nsmul_eq_mul,Nat.card_Ico,mul_one]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · obtain ⟨C,hC,hg⟩ := contact_linear_growth
    exact ⟨C,hC,hg.mono fun _ hn he β hb => hn he e β hb h⟩

theorem walk_fast (contact : Bool) {h : ℝ} (hh : h ≠ 0) (e : Point) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β ∈ Ioo (0:ℝ) (Real.pi/4), ‖walkIntegrand contact N h e β‖ ≤
        C * (N:ℝ) * (β^4)⁻¹ * Real.exp (-c*(N*Real.sqrt β)) := by
  obtain ⟨C,c,hC,hc,hg⟩ := fast_walk_decay hh
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hg,eventually_ge_atTop 1] with N hn hN
  intro he β hβ
  cases contact
  · have hp := hβ.1
    refine (hn he β hβ).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h : β^4 ≤ 1 := pow_le_one₀ hp.le (by linarith [hβ.2,Real.pi_le_four])
    exact (le_mul_of_one_le_right hC.le (by exact_mod_cast hN : (1:ℝ) ≤ N)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_inv₀ (by positivity) |>.mpr h))
  · exact (hn he β hβ).1 e

theorem walk_measurable {N : ℕ} {d : ℝ} {ρ : ℝ → ℝ} (contact : Bool) (h : ℝ) (e : Point)
    (hn : 6 ≤ N) (hev : Even N) (hl : d < Real.pi) (hm : Measurable ρ)
    (hi : IntegrableOn ρ (Ioo 0 Real.pi)) :
    AEStronglyMeasurable (fun β => (ρ β:ℂ) * walkIntegrand contact N h e β)
      (volume.restrict (Ioo 0 d)) := by
  cases contact
  · exact (physicalBulk_integrable hn hev le_rfl hl.le h
      (hi.mono_set (Ioo_subset_Ioo le_rfl hl.le))).1
  · have h' : AEMeasurable (contactWindow N 1 h e) (volume.restrict (Ioo 0 d)) := by
      apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      exact (contactWindow_measurable hn hev 1 h e).comp (show Measurable (fun β : Ioo 0 d =>
        (⟨β.val,β.property.1,β.property.2.trans hl⟩ : Ioo (0:ℝ) Real.pi)) by fun_prop)
    exact (hm.complex_ofReal.aemeasurable.mul h').aestronglyMeasurable

end Pendulum.Spherical
