module

public import QINilpotent.PaperI.ThresholdFlag.Average

/-! For a flow with no fixed vector on a summand, its infinitesimal range is dense there. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}

def slopes (e : ExpChart G L) (S : Action G E) (Y : L) : Submodule ℝ E where
  carrier := {x | ∃ y : E, S.HasD e Y y x}
  zero_mem' := ⟨0,Action.HasD.zero _⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.add hy⟩
  smul_mem' := by
    rintro a b ⟨y,hy⟩
    exact ⟨_,hy.smul a⟩

include hS

theorem increment_slope (Y : L) (x : E) (t : ℝ) :
    S.T (e.exp (t • Y)) x - x ∈ slopes e S Y := by
  refine ⟨inc e S Y x t,?_⟩
  unfold Action.HasD inc
  simp_rw [← (S.T _).intervalIntegral_comp_comm
    ((line_cont hS e Y x).intervalIntegrable _ _),← S.mul,← e.line]
  simpa only [zero_smul,e.zero,S.one] using translate_deriv (line_cont hS e Y x) t

theorem dense (free : ∀ x ∈ M.W, (∀ t : ℝ, S.T (e.exp (t • Y)) x = x) → x = 0)
    (hx : x ∈ M.W) : x ∈ (slopes e S Y).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro y hy
  have fixed (t : ℝ) : S.T (e.exp (t • Y)) y = y := by
    have ho := (Submodule.mem_orthogonal _ _).mp hy _ (increment_slope hS Y y t)
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at ho
    have he := norm_sub_sq_real (S.T (e.exp (t • Y)) y) y
    rw [S.norm] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have hz := free _ (M.mem y) (fun t => by rw [← M.comm,fixed])
  rw [← M.eq hx,← M.symm,hz,inner_zero_left]

end Frequency

end Threshold

end QINilpotent.PaperI
