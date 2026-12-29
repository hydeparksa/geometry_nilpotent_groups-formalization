module

public import QINilpotent.PaperI.BoxCubic.Change

/-! The infinitesimal flag argument applied to the variation composed on the right with the inverse block. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]
variable {A : V →ₗ[ℝ] V} {B : V ≃ₗ[ℝ] V} {p : ℚ} {y z : V}
variable {f}

omit [Fintype ι] in
theorem IsBlock.upper (h : IsBlock f A) : Upper f A := by
  intro r
  change f.high r ≤ (f.high r).comap A
  rw [f.high_eq]
  refine iSup_le fun s => iSup_le fun hs => ?_
  intro x hx
  exact (le_iSup₂ (f := fun s (_ : r ≤ s) => f.layer s) s hs) (h _ _ hx)

theorem AboveTest.upper (t : AboveTest f B A) (b : BlockIso f B) (h : Drops f A) :
    Upper f A := by
  let L := A.comp B.symm.toLinearMap
  have up : Upper f L := by
    intro r
    change f.high r ≤ (f.high r).comap L
    apply f.preserve_high
    apply f.leadingScale.balance.largest_drop f.fits (fun i => L (f.e i))
    intro i j k _
    exact t.change b h (f.in_layer rfl) (f.in_layer rfl) (f.in_layer rfl)
  intro r x hx
  have g : A (B.symm (B x)) ∈ f.high r := up _ _ (b.block.upper r x hx)
  rwa [B.symm_apply_apply] at g

end QINilpotent.PaperI.Geometry
