module

public import QINilpotent.PaperI.NetRange.Theorem
public import QINilpotent.PaperI.ConeContact.Conclusion

/-! The projection to a weight space can be defined on the adapted basis. It need not be orthogonal. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

noncomputable def piece (s : ℚ) : V →ₗ[ℝ] V :=
  f.e.constr ℝ fun j => if f.w j = s then f.e j else 0

theorem piece_basis (s : ℚ) (j : ι) :
    piece f s (f.e j) = if f.w j = s then f.e j else 0 := by simp [piece]

theorem piece_mem (s : ℚ) (x : V) : piece f s x ∈ f.layer s := by
  have eq : Submodule.span ℝ (Set.range f.e) = ⊤ := f.e.span_eq
  have h : x ∈ Submodule.span ℝ (Set.range f.e) := eq.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [piece_basis]
    split
    · exact f.in_layer ‹_›
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem piece_layer (s : ℚ) (h : x ∈ f.layer r) :
    piece f s x = if r = s then x else 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [piece_basis,show f.w j = r from hj]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,a,b]; split <;> simp
  | smul a _ _ h => rw [map_smul,h]; split <;> simp

theorem piece_self (h : x ∈ f.layer s) : piece f s x = x := by rw [piece_layer f s h,ite_eq_left rfl]

theorem piece_lower (h : x ∈ f.high s) (hr : r < s) : piece f r x = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [piece_basis,ite_eq_right (hr.trans_le (show s ≤ f.w j from hj)).ne']
  | zero => rw [map_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul a _ _ h => rw [map_smul,h,smul_zero]

end QINilpotent.PaperI.Geometry
