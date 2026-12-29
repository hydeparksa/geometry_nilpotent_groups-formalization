module

public import QINilpotent.PaperI.PowerPhysical.Fourth

/-! The scalar formulation of pr:pair on the ambient algebra and its consequence by separation. -/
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

/-- A functional on the third layer with an arbitrary extension to the second.
The extension allows the change of section in pr:pair. -/
def Paired : Prop :=
  ∀ p : Dual ℝ H, (∀ a : H, ∀ b ∈ third N, p ⁅a,b⁆ = 0) →
    (∀ x ∈ E, ∀ y ∈ E, p ⁅V.s x,V.s y⁆ = 0) → ∀ z ∈ third N, p z = 0

def brackets : Submodule ℝ H :=
  Submodule.span ℝ {z | ∃ x ∈ E, ∃ y ∈ E, ⁅V.s x,V.s y⁆ = z}

theorem mem_brackets {x y : U} (hx : x ∈ E) (hy : y ∈ E) :
    ⁅V.s x,V.s y⁆ ∈ brackets V E :=
  Submodule.subset_span ⟨_,hx,_,hy,rfl⟩

theorem Paired.separate (h : Paired V E) :
    (third N).toSubmodule ≤ brackets V E ⊔ (⁅(⊤ : LieIdeal ℝ H),third N⁆ : LieIdeal ℝ H).toSubmodule := by
  intro z hz
  by_contra outside
  obtain ⟨p,hp,le⟩ := Submodule.exists_le_ker_of_notMem outside
  refine hp (h p ?_ ?_ z hz)
  · intro a b hb
    exact le (Submodule.mem_sup_right (lie_mem_lie (LieSubmodule.mem_top a) hb))
  · intro x hx y hy
    exact le (Submodule.mem_sup_left (mem_brackets V E hx hy))

end QINilpotent.PaperI.Discrepancy
