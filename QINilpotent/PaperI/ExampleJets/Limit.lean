module

public import QINilpotent.PaperI.ExampleJets.Derivative

/-! Uniformly summable steps give a smooth limit and all uniform bounds survive. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → H → E} {u : H → E}

variable [CompleteSpace E]

theorem Regular.smooth (h : Regular f) (t : TendstoUniformly f u atTop) : Field u := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (h.continuous t).comp H.chart.symm.continuous
  | succ n ih =>
    obtain ⟨v,d⟩ := h.diff.converges
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.deriv t d x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (u ∘ H.coord.symm) = ordinary v from funext fun x => (h.deriv t d x).fderiv]
    have htr : ContDiff ℝ n (fun x : V => transport (-x.1.2)) :=
      (contDiff_infty.mp smooth_transport n).comp contDiff_fst.snd.neg
    exact (ih h.diff d).clm_comp htr

theorem Regular.jets (h : Regular f) (t : TendstoUniformly f u atTop) {m : ℕ} {a : ℝ}
    (j : ∀ i, Jets m a (f i)) : Jets m a u := by
  induction m generalizing E with
  | zero =>
    exact fun g => le_of_tendsto ((t.tendsto_at g).norm)
      (Eventually.of_forall fun i => j i g)
  | succ m ih =>
    refine ⟨fun g => le_of_tendsto ((t.tendsto_at g).norm)
      (Eventually.of_forall fun i => (j i).value g),?_⟩
    obtain ⟨v,d⟩ := h.diff.converges
    rw [h.D_limit t d]
    exact ih h.diff d fun i => (j i).2

omit [CompleteSpace E] in
theorem Jets.const (m : ℕ) {a : ℝ} {e : E} (h : ‖e‖ ≤ a) : Jets m a (fun _ => e) := by
  induction m generalizing E with
  | zero => exact fun _ => h
  | succ m ih =>
    refine ⟨fun _ => h,?_⟩
    rw [show D (fun _ => e) = (fun _ => 0) by funext g; simp [D,Function.comp_def]]
    exact ih (by simpa only [norm_zero] using (norm_nonneg _).trans h)


end QINilpotent.PaperI.Examples.Heis
