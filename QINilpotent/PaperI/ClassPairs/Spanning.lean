module

public import QINilpotent.PaperI.ClassPairs.Inside

/-! The stable brackets span the third layer modulo the fourth. Bracketing the resulting inclusion once more kills the fourth. -/
@[expose] public section
namespace QINilpotent.PaperI.Discrepancy
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure
open LieSubmodule

variable {H U : Type*} [LieRing H] [LieAlgebra ℝ H] [AddCommGroup U] [Module ℝ U]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) (E : Submodule ℝ U)
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {A : L →ₗ[ℝ] H}
    [LieModule.IsNilpotent H H] (b : FirstMap e A N) (fixed : E ≤ fixedLayer A V)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (P : Piece (third N) (fourth N) Z)
    (comm : E ≤ (tensor V P.p).common)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
    (Q : Piece (fourth N) (fifth N) D) (van : Vanishes (tensor V Q.p) ⊤ E E)

include b fixed comm in
theorem Paired.mod_fourth (h : Paired V E) :
    (third N).toSubmodule ≤ brackets V E ⊔ (fourth N).toSubmodule := by
  refine absorb ?_ ((h.separate V E).trans (sup_le_sup_right le_sup_left _))
  intro a z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [lie_add]
  exact Submodule.mem_sup_right ((fourth N).add_mem
    (brackets_action V E b fixed P comm a x hx) ((fourth N).lie_mem hy))

include comm van in
theorem fourth_bot (span : (third N).toSubmodule ≤ brackets V E ⊔ (fourth N).toSubmodule) :
    fourth N = ⊥ := by
  have le : fourth N ≤ fifth N := by
    change (⁅N,third N⁆ : LieIdeal ℝ H).toSubmodule ≤ (fifth N).toSubmodule
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨a,ha,z,hz,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (span hz)
    rw [lie_add]
    exact (fifth N).add_mem (brackets_inside V E P comm Q van ha x hx) (lie_mem_lie ha hy)
  have he : (fourth N).toSubmodule ≤ (⊥ : Submodule ℝ H) := by
    apply absorb
    · intro a z hz
      rw [Submodule.mem_bot] at hz
      rw [hz,lie_zero]
      exact Submodule.zero_mem _
    rw [bot_sup_eq]
    exact le.trans (LieSubmodule.mono_lie le_top le_rfl)
  exact eq_bot_iff.mpr he

end QINilpotent.PaperI.Discrepancy
