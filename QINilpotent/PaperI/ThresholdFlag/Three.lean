module

public import QINilpotent.PaperI.ThresholdFlag.Step

/-! The cut decomposition for a three-direction central flag. -/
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
namespace Step
variable {X Z : L}
    (hZ : Central e S (Space.whole S) Z)
    (hX : Central e S (nextSpace hZ) X)
    (hY : Central e S (nextSpace hX) Y)
    (spans : ∀ g, ∃ r s t : ℝ, g = e.exp (r • Z) * e.exp (s • X) * e.exp (t • Y))

include spans in
omit [CompleteSpace E] in
theorem last : nextSpace hY = Space.fixed S ⊤ := by
  suffices hh : (nextSpace hY).W = (Space.fixed S ⊤).W by
    generalize nextSpace hY = M at *
    generalize Space.fixed S ⊤ = N at *
    cases M
    cases N
    congr
  ext x
  rw [mem,mem,mem,Space.mem_fixed]
  refine ⟨fun hx g _ => ?_,fun hx => ⟨⟨⟨Submodule.mem_top,fun t => hx _ (Subgroup.mem_top _)⟩,
    fun t => hx _ (Subgroup.mem_top _)⟩,fun t => hx _ (Subgroup.mem_top _)⟩⟩
  obtain ⟨r,s,t,rfl⟩ := spans g
  rw [S.mul,S.mul,hx.2 t,hx.1.2 s,hx.1.1.2 r]

noncomputable def three : Flag e S (Fin 3) where
  X := ![Z,X,Y]
  M := ![piece hZ,piece hX,piece hY]
  central := by
    intro i g t x hx
    fin_cases i
    · exact hZ _ _ _ (piece_sub hZ hx)
    · exact hX _ _ _ (piece_sub hX hx)
    · exact hY _ _ _ (piece_sub hY hx)
  free := by
    intro i
    fin_cases i
    · exact piece_free hZ
    · exact piece_free hX
    · exact piece_free hY
  orth := by
    have h10 := (piece_sub hX).trans (flip (piece_orth hZ))
    have h20 := (piece_sub hY).trans ((sub hX).trans (flip (piece_orth hZ)))
    have h21 := (piece_sub hY).trans (flip (piece_orth hX))
    intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact flip h10
    · exact flip h20
    · exact h10
    · exact (ne rfl).elim
    · exact flip h21
    · exact h20
    · exact h21
    · exact (ne rfl).elim
  cover := by
    intro x
    rw [Fin.sum_univ_three]
    change (piece hZ).P x + (piece hX).P x + (piece hY).P x = _
    rw [piece_proj,piece_proj,piece_proj,last hZ hX hY spans,
      (Space.whole S).eq (show x ∈ (Space.whole S).W from Submodule.mem_top)]
    abel

end Step

end Threshold

end QINilpotent.PaperI
