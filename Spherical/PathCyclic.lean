module

public import Spherical.PathBorel

/-!
# Independence of the initial vertex

A cyclic change of the origin on the polygon rotates the list of vertex
weights in the opposite direction. Cyclicity of the finite trace gives
invariance on products. Their dense span determines the path law.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open MeasureTheory

/-- Move the vertex at position i to position i+k, with indices modulo N. -/
def shiftPath (N k : ℕ) : C(Polygon N,Polygon N) :=
  let idx : Fin N → Fin N := fun i =>
    have : NeZero N := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    i - (Fin.ofNat N k)
  ⟨fun X i => X (idx i), continuous_pi fun i => continuous_apply (idx i)⟩

theorem shiftPath_apply {N : ℕ} [NeZero N] (k : ℕ) (X : Polygon N) (i : Fin N) :
    shiftPath N k X i = X (i - (Fin.ofNat N k)) := rfl

private theorem shift_product {N : ℕ} [NeZero N] (k : ℕ) (f : Fin N → C(Point,ℂ)) :
    (jointProduct f).comp (shiftPath N k) = jointProduct (fun i => f (i + (Fin.ofNat N k))) := by
  ext X : 1
  rw [ContinuousMap.comp_apply, jointProduct_apply, jointProduct_apply]
  symm
  apply Finset.prod_equiv (Equiv.addRight (Fin.ofNat N k)) (by simp)
  intro i _
  rw [shiftPath_apply]
  change _ = f (i + Fin.ofNat N k) (X (i + Fin.ofNat N k - Fin.ofNat N k))
  rw [add_sub_cancel_right]

private theorem shift_ofFn {N : ℕ} [NeZero N] {A : Type*} (k : ℕ) (f : Fin N → A) :
    List.ofFn (fun i => f (i + (Fin.ofNat N k))) = (List.ofFn f).rotate k := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp [Fin.val_add, Fin.ofNat]

variable (β : ℝ) (hb : 0 < β ∧ β < Real.pi) (N : ℕ) (hn : 6 ≤ N)

theorem jointIntegral_cyclic (k : ℕ) (F : C(Polygon N,ℂ)) :
    jointIntegral β hb N hn (F.comp (shiftPath N k)) = jointIntegral β hb N hn F := by
  have : NeZero N := ⟨by omega⟩
  let L := jointIntegral β hb N hn
  have he : L.comp (ContinuousMap.compCLM ℂ ℂ (shiftPath N k)) = L := by
    apply ContinuousLinearMap.ext_on (dense_jointProducts N)
    rintro _ ⟨f,rfl⟩
    change jointIntegral β hb N hn ((jointProduct f).comp (shiftPath N k)) =
      jointIntegral β hb N hn (jointProduct f)
    rw [shift_product, jointIntegral_product, jointIntegral_product,
      ← closedWalk_rotate β hb (List.ofFn (fun i => Weight.ofC (f i))) (by simpa) k,
      ← shift_ofFn]
  exact DFunLike.congr_fun he F

theorem closedPathMeasure_cyclic (k : ℕ) :
    MeasurePreserving (shiftPath N k) (closedPathMeasure β hb N hn)
      (closedPathMeasure β hb N hn) :=
  PathRiesz.preserving _ _ _ (jointIntegral_cyclic β hb N hn k)

end Pendulum.Spherical
