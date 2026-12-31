module

public import Spherical.ContactEstimate
public import Spherical.ContactWindow
public import Spherical.IncrementEnvelope

/-!
# The full marked sum at nonzero field

The majorant is uniform in the mark and angle. On the even mesh
the distinct marks are paired by parity. The coincident subtraction
is kept at every finite length and converges to zero.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology Finset

/-- The short-arc estimate of Theorem S38.20, after absorbing the
polynomial in the scaled angle into a slightly slower Gaussian. -/
theorem vorticity_decay {l h : ℝ} (hl : 0 < l) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (he : Even N) (hs : 6 ≤ N)
      (m : ℕ) (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (e : Point), l ≤ β → 0 < m → m < N →
      ‖(vorticityValues N m β h e hb hs he).2‖ ≤
        C * Real.exp (-c*(N*(Real.pi-β)^2)) * markMajorant ((m:ℝ)/N) := by
  obtain ⟨B,b,hB,hb',hbase⟩ := pairWeight_decay hl hh
  obtain ⟨I,i,hI,hi,hinc⟩ := increment_envelope hh
  obtain ⟨R,r,hR,hr,hrad⟩ := radial_envelope hh
  obtain ⟨P,p,hP,hp,hcurl⟩ := curl_envelope hh
  obtain ⟨D,hD,herr⟩ := contact_mesh_error
  let d := min (b/4) (min i (min r p))
  let A := D+(I+R)+(P+16)
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨K,hK,habs⟩ := edge_absorb hd
  refine ⟨(16*B+2*A)*K,d/2,by positivity,by positivity,?_⟩
  filter_upwards [hbase,hrad,eventually_ge_atTop 64] with N hN hR' h64
  intro he hs m β hb e hβ hm hn
  let δ := Real.pi-β
  have hv : 0 < δ := sub_pos.mpr hb.2
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht : 0 ≤ (N:ℝ)*δ^2 := by positivity
  have hx := markMajorant_one ((m:ℝ)/N)
  have h₁ : ‖(vorticityValues N m β h e hb hs he).2‖ ≤
      (N:ℝ) * (B * Real.exp (-b*(N*δ^2))) := by
    rw [pair_probability_norm,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hn'.le
    have hv' := hN he hs m β hb hβ hm hn
    rw [closedPathProbability_integral,← closedPathMeasure_mass β hb N hs,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at hv'
    exact hv'
  refine (contact_combine hn' ht hx hB hb' ha hd (min_le_left _ _) h₁ ?_).trans ?_
  swap
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (habs _ ht)
      (by positivity : 0 ≤ 16*B+2*A)) (zero_le_one.trans hx)).trans_eq ?_
    unfold δ
    ring
  · intro ht'
    have hu : δ ≤ 1/4 := by
      have hs' : 16*δ^2 < 1 := lt_of_mul_lt_mul_left (by
        linarith only [ht'] : (N:ℝ)*(16*δ^2) < N*1) hn'.le
      nlinarith
    have hu' : δ ≤ Real.pi/4 := by linarith [Real.two_le_pi]
    have hb'' : 0 < Real.pi-δ ∧ Real.pi-δ < Real.pi := source_angle ⟨hv,by unfold δ; linarith [hb.1]⟩
    have hd' := (le_min_iff.mp (le_refl d)).2
    have hi' : d ≤ i := (le_min_iff.mp hd').1
    have hr' : d ≤ r := (le_min_iff.mp (le_min_iff.mp hd').2).1
    have hp' : d ≤ p := (le_min_iff.mp (le_min_iff.mp hd').2).2
    have hh' := contact_fine hb'' hs he hm hn hv hu hI hR hP hD hi' hr' hp' e
      (hinc hb'' hs h64 he hm hn hv hu') (hR' hb'' hs he hm hn hv hu)
      (fun hm' hn'' => hcurl hb'' hs h64 he hm' hn'' hv hu')
      (herr hb'' hs h (by omega) he hn.le hv hu)
    simpa only [δ,sub_sub_cancel,A] using hh'

theorem all_contact_decay {l h : ℝ} (hl : 0 < l) (hh : h ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ e : Point,
      ∀ β ∈ Set.Ioo l Real.pi,
      ‖contactWindow N 1 h e β‖ ≤ C * Real.exp (-c*(N*(Real.pi-β)^2)) := by
  obtain ⟨C,c,hC,hc,hv⟩ := vorticity_decay hl hh
  obtain ⟨D,d,hD,hd,hg⟩ := diagonalContact_decay hl hh
  obtain ⟨K,hK,hk⟩ := markMajorant_average
  refine ⟨C*K+D,min c d,by positivity,by positivity,?_⟩
  filter_upwards [hv,hg,hk,eventually_ge_atTop 6] with N hN hG hK' hs
  intro he e β hβ
  have hb : 0 < β ∧ β < Real.pi := ⟨hl.trans hβ.1,hβ.2⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let t := (N:ℝ)*(Real.pi-β)^2
  have ht : 0 ≤ t := by unfold t; positivity
  have ha : Real.exp (-c*t) ≤ Real.exp (-(min c d)*t) := by gcongr; exact min_le_left _ _
  have hb' : Real.exp (-d*t) ≤ Real.exp (-(min c d)*t) := by gcongr; exact min_le_right _ _
  rw [contactWindow_eq _ _ _ hb hs he,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_
    ((hG he hs β hb hβ.1.le e).trans (mul_le_mul_of_nonneg_left hb' hD.le)))
  simp only [one_apply,one_mul,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum
    (fun m hm => hN he hs m β hb e hβ.1.le (mem_Ico.mp hm).1 (mem_Ico.mp hm).2))) hn.le).trans ?_
  rw [← mul_sum,mul_div_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha hC.le) hK'
    (div_nonneg (sum_nonneg fun _ _ => zero_le_one.trans (markMajorant_one _)) hn.le)
    (by positivity)).trans_eq ?_
  unfold t
  ring

/-- Pointwise convergence of the entire mark sum. -/
theorem all_contact_limit {N : ℕ → ℕ} {h ξ : ℝ}
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ n in atTop, Even (N n)) (hh : h ≠ 0)
    (e : Point) (hξ : 0 < ξ) :
    Tendsto (fun n => contactWindow (N n) 1 h e (Real.pi-ξ/Real.sqrt (N n))) atTop
      (𝓝 (limitingContactWindow 1 h ξ)) := by
  have hβ := scaledAngle_mem hN (pow_pos hξ 2)
  simp only [scaledAngle,Real.sqrt_sq hξ.le,Set.mem_Ioo] at hβ
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hβ.and ((hN.eventually (eventually_ge_atTop 6)).and he))
  let M := fun n => N (max n k)
  let β := fun n => Real.pi - ξ/Real.sqrt (M n)
  have hm : Tendsto M atTop atTop :=
    hN.comp (tendsto_atTop_mono (fun n => le_max_left n k) tendsto_id)
  have h₁ (n : ℕ) : 0 < β n ∧ β n < Real.pi := (hk _ (le_max_right n k)).1
  have h₂ (n : ℕ) : 6 ≤ M n := (hk _ (le_max_right n k)).2.1
  have h₃ (n : ℕ) : Even (M n) := (hk _ (le_max_right n k)).2.2
  have hs : Tendsto (fun n => Real.sqrt (M n) * (Real.pi-β n)) atTop (𝓝 ξ) := by
    simpa only [β,sub_sub_cancel] using scaled_mesh hm ξ
  have hv : Tendsto β atTop (𝓝 Real.pi) := by
    have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hm :
      Tendsto (fun n => (M n:ℝ)) atTop atTop)).const_div_atTop ξ
    simpa only [sub_zero,Function.comp_apply,β] using ht.const_sub Real.pi
  obtain ⟨C,c,hC,hc,hg⟩ := vorticity_decay (l := 1) zero_lt_one hh
  let f := fun n m => (vorticityValues (M n) m (β n) h e (h₁ n) (h₂ n) (h₃ n)).2
  have hmark : Tendsto (fun n => (∑ m ∈ Ico 1 (M n), f n m) / (M n:ℂ)) atTop
      (𝓝 (limitingContactWindow 1 h ξ)) := by
    simp only [limitingContactWindow,one_apply,one_mul]
    refine parity_average_singular (F := fun b x => (vorticityLimits b (x,ξ,h)).2) hm h₃ hC ?_ ?_
    · filter_upwards [hm.eventually hg,hv.eventually_const_le (show 1 < Real.pi by
        linarith [Real.two_le_pi])] with n hn hβ'
      intro m hp hq
      refine (hn (h₃ n) (h₂ n) m _ (h₁ n) e hβ' hp hq).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le ?_)
          (zero_le_one.trans (markMajorant_one _)))
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · intro x hx hy p m hp hq
      exact (vorticity_limit (fun _ => e) h₁ h₂ h₃ hm hp hx hy hξ hq hs
        (tendsto_const_nhds (x := h))).2
  have ht := hmark.sub (diagonalContact_limit (fun _ => h) (fun _ => e) h₁ h₂ h₃ hm hv)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have heq := contactWindow_eq (N := M n) 1 h e (h₁ n) (h₂ n) (h₃ n)
  simp only [one_apply,one_mul] at heq
  exact heq.symm.trans (by simp only [β,M,max_eq_left hn])

end Pendulum.Spherical
