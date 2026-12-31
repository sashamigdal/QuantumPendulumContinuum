module

public import Spherical.LoopSites
public import Spherical.LoopTrace

/-!
# Product observations on the loop

Each timed word prescribes the observation at the left endpoint of
each transition. Integrating this cylinder function against the
finite-dimensional loop density gives the trace of the word.
-/

@[expose] public section
noncomputable section
namespace Pendulum.Spherical.Loop
open MeasureTheory

theorem obs_cont (s : ℝ) (L : List Step) : Continuous (obs s L) := by
  induction L generalizing s with
  | nil => exact continuous_const
  | cons p L ih =>
    exact (p.2.continuous.comp (continuous_apply s)).mul (ih _)

def observe (L : List Step) : Test := ⟨obs 0 L, obs_cont 0 L⟩

private theorem obs_eq (s : ℝ) (L : List Step) (w v : Sample)
    (h : ∀ u ∈ sites s L, w u = v u) : obs s L w = obs s L v := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    simp only [sites,List.mem_cons] at h
    rw [obs, obs, h s (.inl rfl), ih _ (fun u hu => h u (.inr hu))]

theorem observe_uses (L : List Step) : Uses (observe L) (sites 0 L).toFinset :=
  fun w v h => obs_eq _ _ w v fun u hu => h u (List.mem_toFinset.mpr hu)

theorem sites_eq (L : List Step) (hne : L ≠ []) :
    sites 0 L = 0 :: (sites 0 L).tail := by
  cases L with
  | nil => contradiction
  | cons => rfl

private theorem sites_valid_at (s : ℝ) (L : List Step) (hne : L ≠ [])
    (hp : ∀ p ∈ L, 0 < p.1) : Valid (finish s L) s (sites s L).tail := by
  induction L generalizing s with
  | nil => contradiction
  | cons p L ih =>
    have hlt : s < s + p.1 := lt_add_of_pos_right _ (hp p List.mem_cons_self)
    cases L with
    | nil => exact hlt
    | cons q L => exact ⟨hlt, ih _ (by simp) fun u hu => hp u (List.mem_cons_of_mem _ hu)⟩

theorem sites_valid (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1) :
    Valid (finish 0 L) 0 (sites 0 L).tail :=
  sites_valid_at 0 L hne hp

/-- Freeze the path up to time `s`. Its past observations already
contribute the scalar `c`, independent of the remaining integrations. -/
private theorem tail_kernel (F : Test) (s : ℝ) (w : Sample) (z : Point) (c : ℂ)
    (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1)
    (hf : ∀ v : Sample, (∀ u ≤ s, v u = w u) → F v = c * obs s L v) :
    tail (finish s L) F (sites s L).tail s (w s) z w = c * kernelWord L (w s) z := by
  induction L generalizing s w c with
  | nil => contradiction
  | cons p L ih =>
    have hlt : s < s + p.1 := lt_add_of_pos_right _ (hp p List.mem_cons_self)
    cases L with
    | nil =>
      simp only [finish,sites,List.tail_cons,tail,add_sub_cancel_left,
        hf w (fun _ _ => rfl),obs,kernelWord]
      ring
    | cons q L =>
      have step (y : Point) :
          tail (finish (s+p.1) (q::L)) F (sites (s+p.1) (q::L)).tail (s+p.1) y z
              (Function.update w (s+p.1) y) =
            (c * p.2 (w s)) * kernelWord (q::L) y z := by
        have h := ih (s+p.1) (Function.update w (s+p.1) y) (c * p.2 (w s))
          (by simp) (fun u hu => hp u (List.mem_cons_of_mem _ hu))
        simp only [Function.update_self] at h
        apply h
        intro v hv
        have hprev (u : ℝ) (hu : u ≤ s) : v u = w u := by
          rw [hv _ (hu.trans hlt.le), Function.update_of_ne (hu.trans_lt hlt).ne]
        rw [hf v hprev, obs, hprev s le_rfl, mul_assoc]
      change (∫ y, K (s+p.1-s) (w s,y) *
        tail (finish (s+p.1) (q::L)) F (sites (s+p.1) (q::L)).tail (s+p.1) y z
          (Function.update w (s+p.1) y) ∂uniform) = _
      simp only [step,add_sub_cancel_left]
      rw [kernelWord, ← mul_assoc, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by ring)

theorem joint_trace (L : List Step) (hne : L ≠ []) (hp : ∀ p ∈ L, 0 < p.1) :
    joint (finish 0 L) (sites 0 L).tail (observe L) = diagonalTrace (opWord L) := by
  rw [← word_trace L hne hp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simpa only [one_mul] using tail_kernel (observe L) 0 (fun _ => x) x 1 L hne hp
    (fun v _ => (one_mul (obs 0 L v)).symm)

end Pendulum.Spherical.Loop
