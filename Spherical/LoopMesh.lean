module

public import Spherical.LoopWord

/-!
# Finite observations of a pinned spherical heat path

The starting point is uniform. Between observation times the transition
density is K. The final transition returns to the starting point. Extra
observation times can be integrated out by the heat semigroup law.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory Filter Topology

abbrev Sample := ℝ → Point
abbrev Test := C(Sample,ℂ)

def Valid (T : ℝ) : ℝ → List ℝ → Prop
  | s, [] => s < T
  | s, u::L => s < u ∧ Valid T u L

variable {T s t : ℝ} {L : List ℝ}

theorem Valid.lt (h : Valid T s L) : s < T := by
  induction L generalizing s with
  | nil => exact h
  | cons t L ih => rw [Valid] at h; exact h.1.trans (ih h.2)

theorem Valid.before (h : Valid T s L) {u : ℝ} (hu : u ≤ s) : Valid T u L := by
  cases L with
  | nil => exact hu.trans_lt h.lt
  | cons t L => rw [Valid] at h ⊢; exact ⟨hu.trans_lt h.1,h.2⟩

theorem Valid.bounds (h : Valid T s L) {u : ℝ} (hu : u ∈ L) : s < u ∧ u < T := by
  induction L generalizing s with
  | nil => simp at hu
  | cons t L ih =>
    rw [Valid] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨h.1,h.2.lt⟩
    · have hi := ih h.2 hu
      exact ⟨h.1.trans hi.1,hi.2⟩

theorem Valid.sorted (h : Valid T s L) : L.SortedLT := by
  induction L generalizing s with
  | nil => exact List.sortedLT_nil
  | cons t L ih =>
    rw [Valid] at h
    exact List.sortedLT_cons.mpr ⟨fun u hu => (h.2.bounds hu).1,ih h.2⟩

theorem valid_of_sorted (ho : L.SortedLT) (hs : s < T)
    (hr : ∀ u ∈ L, s < u ∧ u < T) : Valid T s L := by
  induction L generalizing s with
  | nil => exact hs
  | cons t L ih =>
    rw [List.sortedLT_cons] at ho
    have ht := hr t (by simp)
    exact ⟨ht.1, ih ho.2 ht.2 (fun u hu => ⟨ho.1 u hu,(hr u (List.mem_cons_of_mem _ hu)).2⟩)⟩

def tail (T : ℝ) (F : Test) : List ℝ → ℝ → Point → Point → Sample → ℂ
  | [], s, x, z, w => K (T-s) (x,z) * F w
  | t::L, s, x, z, w => ∫ y, K (t-s) (x,y) *
      tail T F L t y z (Function.update w t y) ∂uniform

def joint (T : ℝ) (L : List ℝ) (F : Test) :=
  ∫ x, tail T F L 0 x x (fun _ => x) ∂uniform

theorem tail_cont {A : Type} [TopologicalSpace A] (T : ℝ) (F : Test) (L : List ℝ)
    (s : ℝ) {x z : A → Point} {w : A → Sample}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun a => tail T F L s (x a) (z a) (w a)) := by
  induction L generalizing A s with
  | nil => exact ((K _).continuous.comp (hx.prodMk hz)).mul (F.continuous.comp hw)
  | cons t L ih =>
    simp only [tail]
    apply param
    exact ((K _).continuous.comp ((hx.comp continuous_fst).prodMk continuous_snd)).mul
      (ih _ continuous_snd (hz.comp continuous_fst)
        ((hw.comp continuous_fst).update t continuous_snd))

theorem tail_int (T : ℝ) (F : Test) (L : List ℝ)
    (t s : ℝ) (x z : Point) (w : Sample) :
    Integrable (fun y => K (t-s) (x,y) *
      tail T F L t y z (Function.update w t y)) uniform :=
  cint (((K _).continuous.comp (continuous_const.prodMk continuous_id)).mul
    (tail_cont _ _ _ _ continuous_id continuous_const (continuous_const.update t continuous_id)))

theorem joint_int (T : ℝ) (L : List ℝ) (F : Test) :
    Integrable (fun x => tail T F L 0 x x (fun _ => x)) uniform :=
  cint (tail_cont _ _ _ _ continuous_id continuous_id (continuous_pi fun _ => continuous_id))

theorem tail_same {F G : Test} {w v : Sample} {z x : Point}
    (H : ∀ r : Sample, F (fun u => if u ∈ L then r u else w u) =
      G (fun u => if u ∈ L then r u else v u)) (h : Valid T s L) :
    tail T F L s x z w = tail T G L s x z v := by
  induction L generalizing w v s x with
  | nil => simpa [tail] using congrArg (K (T-s) (x,z) * ·) (H w)
  | cons t L ih =>
    rw [Valid] at h
    simp only [tail]
    refine integral_congr_ae (.of_forall fun y => congrArg (_ * ·) (ih ?_ h.2))
    intro r
    have e (w : Sample) :
        (fun u => if u ∈ L then r u else Function.update w t y u) =
        (fun u => if u ∈ t::L then Function.update r t y u else w u) := by
      funext u
      by_cases he : u = t
      · subst u
        have hn : t ∉ L := fun ht => lt_irrefl _ (h.2.bounds ht).1
        simp [hn]
      · simp [he]
    rw [e,e]
    exact H _

theorem tail_merge (F : Test) (x z : Point) (w : Sample)
    (hst : s < t) (h : Valid T t L) :
    (∫ y, K (t-s) (x,y) * tail T F L t y z w ∂uniform) = tail T F L s x z w := by
  cases L with
  | nil =>
    change t < T at h
    simp only [tail, ← mul_assoc]
    rw [integral_mul_const,K_comp (by linarith) (by linarith),show t-s+(T-t)=T-s by ring]
  | cons u L =>
    rw [Valid] at h
    let g := fun v => tail T F L u v z (Function.update w u v)
    have cg : Continuous g := tail_cont _ _ _ _ continuous_id continuous_const
      (continuous_const.update u continuous_id)
    have hi : Integrable (Function.uncurry fun y v => K (t-s) (x,y) *
        (K (u-t) (y,v) * g v)) (uniform.prod uniform) := by
      apply cint
      unfold Function.uncurry
      fun_prop
    simp only [tail,← integral_const_mul]
    rw [integral_integral_swap hi]
    refine integral_congr_ae (.of_forall fun v => ?_)
    change (∫ y, K (t-s) (x,y) * (K (u-t) (y,v) * g v) ∂uniform) = _
    simp_rw [← mul_assoc]
    rw [integral_mul_const,K_comp (by linarith) (by linarith [h.1]),show t-s+(u-t)=u-s by ring]

def Uses (F : Test) (U : Finset ℝ) : Prop :=
  ∀ w v : Sample, (∀ u ∈ U, w u = v u) → F w = F v

theorem tail_filter {F : Test} {U : Finset ℝ} (hf : Uses F U)
    (h : Valid T s L) (x z : Point) (w : Sample) :
    tail T F L s x z w = tail T F (L.filter (· ∈ U)) s x z w := by
  induction L generalizing s x w with
  | nil => rfl
  | cons t L ih =>
    rw [Valid] at h
    by_cases ht : t ∈ U
    · simp only [List.filter_cons,decide_eq_true ht,ite_true,tail]
      exact integral_congr_ae (.of_forall fun y => congrArg (_ * ·) (ih h.2 y _))
    · have e (y : Point) : tail T F L t y z (Function.update w t y) = tail T F L t y z w := by
        apply tail_same _ h.2
        intro r
        apply hf
        intro u hu
        have hn : u ≠ t := by rintro rfl; exact ht hu
        simp [hn]
      simp only [List.filter_cons,decide_eq_false ht,Bool.false_eq_true,ite_false,tail,e]
      rw [tail_merge F x z w h.1 h.2]
      exact ih (h.2.before h.1.le) x w

end Pendulum.Spherical.Loop
