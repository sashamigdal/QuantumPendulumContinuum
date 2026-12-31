module

public import Spherical.DiagonalContact

/-!
# Separating the physical radius from the contact weights

The radius equals one at π/3. Each of the two curls in a contact is
quadratic in the physical vectors, so the whole weight is homogeneous
of degree four in the radius. These identities hold for every tuple,
independently of the edge constraints or of the phase.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical
open scoped RealInnerProductSpace Matrix

theorem radius_four_bound {β : ℝ} (hb : 0 < β ∧ β < Real.pi) :
    |polygonRadius β|^4 ≤ (Real.pi/2)^4 * (β^4)⁻¹ := by
  have hβ := hb.1
  have h := Real.mul_le_sin (show 0 ≤ β/2 by linarith) (show β/2 ≤ Real.pi/2 by linarith [hb.2])
  have hs : 0 < Real.sin (β/2) := lt_of_lt_of_le (by positivity) h
  rw [← div_eq_mul_inv,← div_pow,polygonRadius,abs_of_pos (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(div_le_iff₀ Real.pi_pos).mp (show β/Real.pi ≤ Real.sin (β/2) by
    convert h using 1; ring)]

private theorem scale_cross (a b c d : Space) (r : ℝ) :
    (((r • a : Space).ofLp ⨯₃ (r • b : Space).ofLp) ⬝ᵥ
      ((r • c : Space).ofLp ⨯₃ (r • d : Space).ofLp)) =
      r^4 * ((a.ofLp ⨯₃ b.ofLp) ⬝ᵥ (c.ofLp ⨯₃ d.ofLp)) := by
  have dot (v w : Space) : v.ofLp ⬝ᵥ w.ofLp = ⟪v,w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rw [cross_dot_cross,cross_dot_cross]
  simp only [dot,real_inner_smul_left,real_inner_smul_right]
  ring

def diagonalWeight {N : ℕ} (β : ℝ) (X : Polygon N) : ℝ :=
  (markEdge β X 0).curl (polygonMean β X) ⬝ᵥ (markEdge β X 0).curl (polygonMean β X)

theorem contact_scaling {N : ℕ} (m : ℕ) (β : ℝ) (X : Polygon N) :
    pairWeight m β X = (polygonRadius β)^4 * pairWeight m (Real.pi/3) X ∧
    diagonalWeight β X = (polygonRadius β)^4 * diagonalWeight (Real.pi/3) X := by
  let r := polygonRadius β
  let u := markEdge β X
  let v := markEdge (Real.pi/3) X
  let A := polygonMean β X
  let B := polygonMean (Real.pi/3) X
  have h1 : polygonRadius (Real.pi/3) = 1 := by
    rw [polygonRadius,show Real.pi / 3 / 2 = Real.pi / 6 by ring,Real.sin_pi_div_six]
    norm_num
  have hA : A = r • B := by
    simp only [A,B,polygonMean,h1,one_smul]
    rw [smul_comm r,Finset.smul_sum (r := r)]
  have hs (k : ℕ) : (u k).start = r • (v k).start := by
    simp only [u,v,markEdge,h1,one_smul,r]
  have ht (k : ℕ) : (u k).stop = r • (v k).stop := by
    simp only [u,v,markEdge,h1,one_smul,r]
  have hj (k : ℕ) : (u k).jump = r • (v k).jump := by
    rw [MarkEdge.jump,hs,ht,← smul_sub]
    rfl
  have ha (k : ℕ) : (u k).centered A = r • (v k).centered B := by
    rw [MarkEdge.centered,MarkEdge.mid,hs,ht,← smul_add,smul_comm _ r,hA,← smul_sub]
    rfl
  have hw (k : ℕ) (c : ℝ) : c • (u k).jump - (N:ℝ)⁻¹ • ((u k).start-A) =
      r • (c • (v k).jump - (N:ℝ)⁻¹ • ((v k).start-B)) := by
    rw [hs,hA,hj,← smul_sub,smul_comm c r,smul_comm (N:ℝ)⁻¹ r,← smul_sub]
  have hc (j k : ℕ) (c : ℝ) :
      (u j).contact (u k) A N c = r^4 * (v j).contact (v k) B N c := by
    rw [MarkEdge.contact,MarkEdge.curl,hw,hj,ha,scale_cross,MarkEdge.contact,mul_neg,MarkEdge.curl]
  have hcurl (j k : ℕ) :
      (u j).curl A ⬝ᵥ (u k).curl A = r^4 * ((v j).curl B ⬝ᵥ (v k).curl B) := by
    simp only [MarkEdge.curl,ha,hj,scale_cross]
  refine ⟨?_,hcurl 0 0⟩
  change (u 0).weight (u m) A N _ = r^4 * (v 0).weight (v m) B N _
  rw [MarkEdge.weight,hcurl,hc,hc,MarkEdge.weight]
  ring

end Pendulum.Spherical
