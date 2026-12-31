module

public import Spherical.PathCyclic

/-!
# Almost sure closure of the spherical polygon

The squared cosine error on the first edge has zero integral even
before the return limit. Cyclic invariance transfers this conclusion to
every edge, including the one that joins the last vertex to the first.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)

private theorem interior_constraint (i j : Fin N) (hij : j.val = i.val + 1) :
    ∀ᵐ X ∂closedPathMeasure β hb N hn, ⟪(X i).val, (X j).val⟫ = Real.cos β := by
  let F : C(Polygon N,ℝ) :=
    ⟨fun X => (⟪(X i).val, (X j).val⟫ - Real.cos β)^2, by fun_prop⟩
  have hz (s : ℝ) : regularPath β N s (PathRiesz.liftReal F) = 0 := by
    rw [← map_zero (regularPath β N s), regularPath_apply, regularPath_apply,
      pathExpectation, pathExpectation]
    apply integral_congr_ae
    filter_upwards with x
    apply pathIntegral_congr
    intro X _ hX
    have he : F (prefixPath N X) = 0 := by
      change (⟪(X i.val).val, (X j.val).val⟫ - Real.cos β)^2 = 0
      rw [hij, hX _ i.isLt, sub_self, zero_pow (by decide : 2 ≠ 0)]
    rw [PathRiesz.liftReal_apply, he, Complex.ofReal_zero, zero_apply]
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    (closedPathMeasure_limit β hb N hn (PathRiesz.liftReal F)) tendsto_const_nhds
    (Eventually.of_forall hz)
  have hreal : (∫ X, F X ∂closedPathMeasure β hb N hn) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero]
    exact h0
  have ha := (integral_eq_zero_iff_of_nonneg (f := F) (fun _ => sq_nonneg _)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hreal
  filter_upwards [ha] with X hX
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hX)

/-- All cyclic constraints hold simultaneously under the closed path law. -/
theorem closedPathMeasure_edges :
    ∀ᵐ X ∂closedPathMeasure β hb N hn, ∀ i j : Fin N, j.val = (i.val + 1) % N →
      ⟪(X i).val, (X j).val⟫ = Real.cos β := by
  have : NeZero N := ⟨by omega⟩
  have ho : (1 : Fin N).val = 1 := by
    change (1 : ℕ) % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [ae_all_iff]
  intro i
  have hp := closedPathMeasure_cyclic β hb N hn (-i).val
  have h : ∀ᵐ X ∂(closedPathMeasure β hb N hn).map (shiftPath N (-i).val),
      ⟪(X 0).val, (X 1).val⟫ = Real.cos β := by
    rw [hp.map_eq]
    exact interior_constraint β hb N hn 0 1 ho
  have hi : Fin.ofNat N (-i).val = -i := Fin.ext (Nat.mod_eq_of_lt (-i).isLt)
  filter_upwards [ae_of_ae_map hp.measurable.aemeasurable h] with X hX
  intro j hj
  have he : j = i + 1 := Fin.ext (by rw [Fin.val_add, ho, hj])
  rwa [shiftPath_apply, shiftPath_apply, hi, sub_neg_eq_add, sub_neg_eq_add, zero_add,
    add_comm (1 : Fin N), ← he] at hX

/-- With the physical radius the closed walk has unit sides almost surely. -/
theorem closedPathMeasure_unit_edges :
    ∀ᵐ X ∂closedPathMeasure β hb N hn, ∀ i j : Fin N, j.val = (i.val + 1) % N →
      ‖polygonRadius β • (X i).val - polygonRadius β • (X j).val‖ = 1 := by
  filter_upwards [closedPathMeasure_edges β hb N hn] with X hX
  exact fun i j h => polygon_unit_edge β hb _ _ (hX i j h)

end Pendulum.Spherical
