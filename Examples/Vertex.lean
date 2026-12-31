module

public import Spherical

/-!
# The two ways to approach opposite marks with vertices

For N = 4(n+2) take exactly half the walk or one vertex farther.
Both marks tend to the same fraction, but the second endpoint phase
has opposite signs on the two sequences.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.VertexExample
open Filter Topology MeasureTheory

def length (n : ℕ) := 4 * (n+2)
def mark (even : Bool) (n : ℕ) := 2 * (n+2) + if even then 0 else 1
def angle (n : ℕ) := 1 / Real.sqrt (length n)

theorem branch (even : Bool) (n : ℕ) : evenMark (mark even n) = even := by
  cases even <;> simp [evenMark, mark]

theorem opposite (even : Bool) (h : ℝ) :
    Tendsto (fun n => vertexWalk (length n) (mark even n) (Real.pi-angle n) h)
      atTop (𝓝 (form (phase (2*h) * rotor h (1/2))
        (phase (if even then -(2*h) else 2*h) * rotor (-h) (1/2)))) := by
  have hN : Tendsto length atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ length n by unfold length; omega) tendsto_id
  have he : ∀ᶠ n in atTop, Even (length n) :=
    .of_forall fun n => ⟨2 * (n+2), by unfold length; omega⟩
  have hp (n) : (0:ℝ) < length n := by unfold length; positivity
  have hm : Tendsto (fun n => (mark even n : ℝ) / length n) atTop (𝓝 (1/2)) := by
    have ht : Tendsto (fun n => (length n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_iff.mpr hN
    have hlim := (tendsto_const_nhds (x := (if even then 0 else 1 : ℝ))).div_atTop ht
    have ha := hlim.const_add ((1:ℝ)/2)
    rw [add_zero] at ha
    refine ha.congr' (.of_forall fun n => ?_)
    have e : (mark even n : ℝ) = (length n:ℝ)/2 + (if even then 0 else 1 : ℝ) := by
      cases even <;> simp [length, mark] <;> ring
    change _ = (mark even n : ℝ) / length n
    rw [e, add_div]
    have hh := (hp n).ne'
    field_simp
  have hs : Tendsto (fun n => Real.sqrt (length n) * angle n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    exact (mul_one_div _ _ |>.trans (div_self (Real.sqrt_pos.mpr (hp n)).ne')).symm
  have hv := vertex_limit hN he (.of_forall (branch even)) (by norm_num) (by norm_num)
    zero_lt_one hm hs (tendsto_const_nhds (x := h))
  norm_num [vertexHeatTrace, vertexZ, secondPhaseArg] at hv
  exact hv

end Pendulum.Spherical.VertexExample
