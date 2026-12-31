module

public import Spherical.VectorField

/-!
# The change in the heat operator under a vector source

The difference of the two heat operators is a time integral with the
difference of the two potentials inserted between them. This identity
follows by telescoping the discrete powers before passing to the limit.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open Filter Topology Set MeasureTheory

theorem tiltPotential_zero (e : Point) (a : ℝ) : tiltPotential e a 0 = potential a := by
  rw [tiltPotential,zero_smul,add_zero,norm_smul,point_norm,mul_one,Real.norm_eq_abs,
    ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,zero_smul,add_zero,← Complex.coe_smul,
    smul_pow,← smul_sub,smul_smul,potential]
  congr 1
  ring

theorem tiltedRotor_zero (e : Point) (a t : ℝ) : tiltedRotor e a t 0 = rotor a t := by
  rw [tiltedRotor,tiltPotential_zero,rotor]

private def tiltedWalk (e : Point) (a z : ℝ) (n : ℕ) := tiltPair e (mesh n) a z
private def tiltedDefect (e : Point) (a z : ℝ) (n : ℕ) :=
  (2*(mesh n)^2)⁻¹ • (tiltedWalk e a z n - step (mesh n)^2)

private theorem tiltedDefect_strong (e : Point) (a z : ℝ) :
    Strong (tiltedDefect e a z) (tiltPotential e a z) :=
  tilt_quotient_limit e z mesh_limit mesh_pos tendsto_const_nhds

private theorem tiltedWalk_decomp (e : Point) (a z : ℝ) :
    ∀ᶠ n in atTop, tiltedWalk e a z n = step (mesh n)^2 + (2*(mesh n)^2) • tiltedDefect e a z n := by
  filter_upwards [mesh_pos] with n hn
  rw [tiltedDefect,smul_inv_smul₀ (by positivity : 2*(mesh n)^2 ≠ 0),add_sub_cancel]

private theorem tilt_power (e : Point) (a z : ℝ) {r : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hr : Tendsto (fun n => (r n:ℝ) * (2*(mesh n)^2)) atTop (𝓝 t)) :
    Strong (fun n => tiltedWalk e a z n ^ r n) (tiltedRotor e a t z) := by
  have h := tiltedDefect_strong e a z
  obtain ⟨_,hC⟩ := h.bound
  exact ⟨⟨1,.of_forall fun n => power_bound (tiltPair_norm _ _ _ _) _⟩,
    dysonOp_strong mesh_limit mesh_pos (.of_forall fun n => tiltPair_norm _ _ _ _)
      hC (tiltedWalk_decomp e a z) h.point ht hr⟩

theorem tiltedRotor_add (e : Point) (a z : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tiltedRotor e a (s+t) z = tiltedRotor e a s z * tiltedRotor e a t z := by
  have h := tiltedDefect_strong e a z
  obtain ⟨_,hC⟩ := h.bound
  exact dysonOp_add mesh_limit mesh_pos (.of_forall fun n => tiltPair_norm _ _ _ _)
    hC (tiltedWalk_decomp e a z) h.point hs ht

theorem tiltedRotor_hs (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 < t) :
    HS (tiltedRotor e a t z) ∧ hsNorm (tiltedRotor e a t z) ≤ smoothingBound t := by
  let r := fun n => ⌊t/(2*(mesh n)^2)⌋₊
  have h : Tendsto (fun n => (r n:ℝ) * (2*(mesh n)^2)) atTop (𝓝 t) :=
    floor_clock mesh_limit mesh_pos ht.le
  have h' : Tendsto (fun n => 2 * ((r n:ℝ)*(mesh n)^2)) atTop (𝓝 t) :=
    h.congr' (.of_forall fun _ => by ring)
  exact strong_hs (tilt_block e z ht mesh_limit mesh_pos (tendsto_const_nhds (x := a)) h').2.1
    (tilt_power e a z ht.le h).point

private theorem tilt_cont (e : Point) (a z : ℝ) (v : Modes) :
    ContinuousOn (fun t => tiltedRotor e a t z v) (Ici 0) := by
  have h := tiltedDefect_strong e a z
  obtain ⟨_,hC⟩ := h.bound
  exact dysonOp_continuous mesh_limit mesh_pos (.of_forall fun n => tiltPair_norm _ _ _ _)
    hC (tiltedWalk_decomp e a z) h.point v

theorem tilt_insert_cont (e : Point) (a z t : ℝ) (W : Op) (v : Modes) :
    ContinuousOn (fun u => tiltedRotor e a (t-u) z (W (rotor a u v))) (Icc 0 t) := by
  intro u hu
  let y := fun s => W (rotor a s v)
  have hy : ContinuousWithinAt y (Icc 0 t) u :=
    W.continuous.continuousAt.comp_continuousWithinAt
      ((rotor_continuous a v u hu.1).mono Icc_subset_Ici_self)
  have ht : Tendsto (fun s => t-s) (𝓝[Icc 0 t] u) (𝓝[Ici 0] (t-u)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_nonneg.mpr hs.2
  have h₁ := (tilt_cont e a z (y u) _ (sub_nonneg.mpr hu.2)).tendsto.comp ht
  have h₂ : Tendsto (fun s => tiltedRotor e a (t-s) z (y s - y u)) (𝓝[Icc 0 t] u) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp hy.tendsto)
    exact .of_forall fun _ => contraction (dysonOp_norm _ _) _
  change Tendsto (fun s => tiltedRotor e a (t-s) z (y s)) _ (𝓝 (tiltedRotor e a (t-u) z (y u)))
  simpa only [zero_add,Function.comp_apply,map_sub,sub_add_cancel] using h₂.add h₁

theorem tiltedRotor_difference (e : Point) (a z : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Modes) :
    (tiltedRotor e a t z - rotor a t) v = ∫ u in (0:ℝ)..t,
      tiltedRotor e a (t-u) z ((tiltPotential e a z - potential a) (rotor a u v)) := by
  let r := fun n => ⌊t/(2*(mesh n)^2)⌋₊
  let P := tiltedWalk e a z
  let R := tiltedWalk e a 0
  let D := fun n => tiltedDefect e a z n - tiltedDefect e a 0 n
  have hD : Strong D (tiltPotential e a z - potential a) := by
    simpa only [sub_eq_add_neg,D,tiltPotential_zero] using
      (tiltedDefect_strong e a z).add (tiltedDefect_strong e a 0).neg
  obtain ⟨C,hC⟩ := hD.bound
  have hR {s : ℝ} {k : ℕ → ℕ} (hs : 0 ≤ s)
      (hk : Tendsto (fun n => (k n:ℝ) * (2*(mesh n)^2)) atTop (𝓝 s)) :
      Strong (fun n => R n ^ k n) (rotor a s) := by
    rw [← tiltedRotor_zero e]
    exact tilt_power e a 0 hs hk
  let g := fun n i => (P n ^ (r n-1-i)) (D n ((R n ^ i) v))
  have hlim : Tendsto (fun n => 2 * (mesh n)^2) atTop (𝓝 0) := by
    simpa using (mesh_limit.pow 2).const_mul 2
  have hr : Tendsto (fun n => (r n:ℝ) * (2*(mesh n)^2)) atTop (𝓝 t) :=
    floor_clock mesh_limit mesh_pos ht
  have h := ((tilt_power e a z ht hr).point v).sub ((hR ht hr).point v)
  refine tendsto_nhds_unique_of_eventuallyEq h
    (riemann_limit hlim (mesh_pos.mono fun _ hn => by positivity) hr ht _ g
      (tilt_insert_cont _ _ _ _ _ _) ⟨C*‖v‖,?_⟩ ?_) ?_
  · filter_upwards [hC] with n hn i _
    exact (contraction (power_bound (tiltPair_norm _ _ _ _) _) _).trans
      (((D n).le_opNorm _).trans (mul_le_mul hn
        (contraction (power_bound (tiltPair_norm _ _ _ _) _) _) (norm_nonneg _) ((norm_nonneg _).trans hn)))
  · intro u hu i hir hi
    have hrest := clock_rest hlim hr hi hir
    exact (tilt_power e a z (sub_nonneg.mpr hu.2.le) hrest).vary
      (hD.vary ((hR hu.1.le hi).point v))
  · filter_upwards [tiltedWalk_decomp e a z,tiltedWalk_decomp e a 0] with n hn hm
    have he : P n = R n + (2*(mesh n)^2) • D n := by
      unfold P R D
      rw [hn,hm,smul_sub]
      abel
    exact sub_eq_iff_eq_add'.mpr (first_defect he _ _)

end Pendulum.Spherical
