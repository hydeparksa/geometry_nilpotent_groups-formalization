module

public import QINilpotent.PaperI.BoxVariation.Linear

/-! The strictly decreasing condition can be read on a basis or on arbitrary homogeneous vectors. -/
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

def Drops (A : V →ₗ[ℝ] V) :=
  ∀ (j : ι) {s : ℚ}, s ∈ levels f → f.w j ≤ s → piece f s (A (f.e j)) = 0

variable {f}

theorem Drops.layer (h : Drops f A) (hx : x ∈ f.layer r) (lev : s ∈ levels f)
    (le : r ≤ s) : piece f s (A x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j,hj,rfl⟩ := m
    exact h j lev ((show f.w j = r from hj).le.trans le)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | smul a _ _ m => rw [map_smul,map_smul,m,smul_zero]

theorem Drops.comp (h : Drops f A) (hb : IsBlock f B.toLinearMap) :
    Drops f (A.comp B.toLinearMap) := by
  intro j s hs le
  exact h.layer (hb _ _ (f.in_layer rfl)) hs le

end QINilpotent.PaperI.Geometry
