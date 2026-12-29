module

public import QINilpotent.PaperI.BoxRecords.Theorem

/-! The diagonal blocks may come from different ordinary limits. Take one flag automorphism per weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable (A : ℚ → V ≃ₗ[ℝ] V)

noncomputable def stack := interpolate f (fun j => A (f.w j) (f.e j))

theorem stack_block : IsBlock f (stack f A) := interpolate_block f _

theorem stack_on (hx : x ∈ f.layer s) :
    stack f A x = piece f s (A s x) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [stack,interpolate_eval,show f.w j = s from hj]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,a,b,map_add,map_add]
  | smul a _ _ h => rw [map_smul,h,map_smul,map_smul]

variable {f A}

theorem stack_identity (h : ∀ s, FlagIso f (A s)) :
    (stack f (fun s => (A s).symm)).comp (stack f A) = LinearMap.id := by
  refine f.e.ext fun j => ?_
  have hx := f.in_layer (i := j) rfl
  rw [LinearMap.comp_apply,stack_on f _ (stack_block f A _ _ hx),stack_on f A hx,
    (h _).piece_inverse hx,LinearMap.id_apply]

theorem stack_common (h : ∀ s, FlagIso f (A s)) (hx : x ∈ τ.common) :
    stack f A x ∈ τ.common := by
  rw [stack_on f A (f.first_le (τ.common_le_first hx))]
  exact piece_common _ _ ((h _).common _ |>.mpr hx)

theorem FlagIso.symm {a : V ≃ₗ[ℝ] V} (h : FlagIso f a) : FlagIso f a.symm := by
  refine ⟨h.inv,h.upper,fun x => ?_⟩
  simpa only [a.apply_symm_apply] using (h.common (a.symm x)).symm

end QINilpotent.PaperI.Geometry
