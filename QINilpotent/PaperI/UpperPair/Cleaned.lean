module

public import QINilpotent.PaperI.UpperPair.Physical
public import QINilpotent.PaperI.UpperForm.Clean

/-! The change of section preserves the diagonal tensor and the skew pairing on the stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Discrepancy

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) {p : Dual ℝ M}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {m : L →ₗ[ℝ] M}
    {n : ℕ} (A : Diagonal (tensor V p) (Fin n))

include A

theorem cleaned_diagonal (kill : ∀ a ∈ fourth I, p a = 0) :
    ∃ B : Diagonal (tensor (corrected V p A) p) (Fin n),
      ∀ i y, Loops.tau (corrected V p A) p (B.e i) y = 0 := by
  rw [corrected_tensor V p A kill]
  exact ⟨A,clean V p A kill⟩

theorem cleaned_zero (kill : ∀ a ∈ fourth I, p a = 0)
    {E : Submodule ℝ U} (inside : E ≤ (tensor V p).common)
    (zero : ∀ x ∈ E, ∀ y ∈ E, p ⁅V.s x,V.s y⁆ = 0) :
    E ≤ orth (Loops.tau (corrected V p A) p) E := by
  intro x hx
  refine mem_orth.mpr fun y hy => ?_
  rw [unchanged V p A kill ((tensor V p).common_le_first (inside hx))
    ((tensor V p).common_le_first (inside hy))]
  exact zero _ hx _ hy

end QINilpotent.PaperI.Upper
