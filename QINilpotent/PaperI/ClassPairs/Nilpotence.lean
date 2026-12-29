module

public import QINilpotent.PaperI.ClassPairs.Separation

/-! Iterating the ambient lower central series removes the action term in the separation argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Discrepancy
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure
open LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [LieModule.IsNilpotent H H]

theorem absorb {I : LieIdeal ℝ H} {B : Submodule ℝ H}
    (stable : ∀ a : H, ∀ b ∈ B, ⁅a,b⁆ ∈ B)
    (le : I.toSubmodule ≤ B ⊔ (⁅(⊤ : LieIdeal ℝ H), I⁆ : LieIdeal ℝ H).toSubmodule) :
    I.toSubmodule ≤ B := by
  have approx (n : ℕ) : I.toSubmodule ≤ B ⊔ (layer H n).toSubmodule := by
    induction n with
    | zero => simp [layer,LieModule.lowerCentralSeries_zero]
    | succ n ih =>
      refine le.trans (sup_le le_sup_left ?_)
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
      rintro _ ⟨x,_,y,hy,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih hy)
      rw [lie_add,layer,LieModule.lowerCentralSeries_succ]
      exact Submodule.mem_sup.mpr ⟨_,stable x u hu,_,lie_mem_lie (LieSubmodule.mem_top x) hv,rfl⟩
  obtain ⟨n,hn⟩ := LieModule.IsNilpotent.nilpotent ℝ H H
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (approx n hz)
  change v ∈ LieModule.lowerCentralSeries ℝ H H n at hv
  rw [hn,LieSubmodule.mem_bot] at hv
  rwa [hv,add_zero]

end QINilpotent.PaperI.Discrepancy
