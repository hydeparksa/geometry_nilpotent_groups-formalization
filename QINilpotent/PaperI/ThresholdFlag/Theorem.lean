module

public import QINilpotent.PaperI.ThresholdFlag.Existence
public import QINilpotent.PaperI.ThresholdFlag.Heis
public import QINilpotent.PaperI.ThresholdFlag.Bounds

/-! Every finite-dimensional nilpotent exponential group has standard angular cuts for every strongly continuous orthogonal representation. -/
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
    {S : Action G E} {Y : L}
namespace Step
variable {M : Space S} {x : E}
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) {k : ℕ}
variable [CompleteSpace E]

theorem descend (triv : Trivial C M k) (fixed : (Space.fixed S ⊤).W ≤ M.W) : Finishes e M := by
  induction k generalizing M with
  | zero =>
    have hh : M.W = (Space.fixed S ⊤).W := by
      refine le_antisymm (fun x hx => (Space.mem_fixed _ _).mpr ?_) fixed
      intro g _
      obtain ⟨a,rfl⟩ := e.exp.surjective g
      exact triv a (by rw [C.start]; exact Submodule.mem_top) x hx
    have eq : M = Space.fixed S ⊤ := by
      generalize Space.fixed S ⊤ = N at *
      cases M
      cases N
      congr
    rw [eq]
    exact stop e S
  | succ k ih =>
    let b := finBasis ℝ (C.stage k)
    apply over_list C b Finset.univ triv fixed
    intro N _ hn tr hb
    exact ih (generate C tr b (fun i => hb i (Finset.mem_univ _))) hn

end Step

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) [CompleteSpace E]

include C in
theorem flag_exists (S : Action G E) : ∃ n : ℕ, Nonempty (Flag e S (Fin n)) := by
  refine Step.complete (Step.descend C (k := c) ?_ le_top)
  intro a ha x _
  rw [C.stop,Submodule.mem_bot] at ha
  rw [ha,e.zero,S.one]

end Threshold

end QINilpotent.PaperI
