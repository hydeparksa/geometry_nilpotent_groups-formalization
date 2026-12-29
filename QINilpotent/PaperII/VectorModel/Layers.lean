module

public import QINilpotent.PaperII.VectorModel.String

/-! Paper II §13, split:layers for the first coordinate. The extra letter is the off-diagonal block attached to the highest vector. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
open Serre PeriodicModel
variable {ι : Type*} [DecidableEq ι] [Fintype I] {o : ι} {A : Datum ι}
    {r : Chevalley K (A.base o) (Matrix I I K)} {s : Signs K I}
    {a b : I → K} {q : K}

theorem embed_generated (r : Chevalley K (A.base o) (Matrix I I K)) :
    (r.map embed).generated.toSubmodule = r.generated.toSubmodule.map pad := by
  have t : (r.map embed).generated = r.generated.map embed := by
    rw [Chevalley.generated,Chevalley.generated,LieSubalgebra.map_lieSpan,
      Set.image_union,← Set.range_comp,← Set.range_comp]
    rfl
  rw [t]
  rfl

variable [CharZero K] (d : 3 ≤ Fintype.card I)

theorem Line.block_highest (h : Line s r a 1) :
    PeriodicModel.Highest (s.vector d) (r.map embed) (s.block a) where
  ordinary := by rw [embed_generated,h.ordinary]; rfl
  regular i := by
    intro e
    exact h.regular i (pad_injective (show pad (r.H i) = pad 0 from e.trans (map_zero pad).symm))
  marked := h.marked
  mem := ⟨a,rfl⟩
  ne := s.block_ne h.ne
  high i := by
    change ⁅pad (r.Y i),s.block a⁆ = 0
    rw [s.pad_block (h.opposite i),h.high,map_zero]
  weight i := by
    change ⁅pad (r.H i),s.block a⁆ = _
    rw [s.pad_block (h.toral i),h.vector_weight,map_smul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [IsAlgClosed K]

theorem vector_layers (R : Realisation V A o) (p : R.Independent)
    (h : Line s r a 1) (m : Row A o 2) :
    Nonempty (Layers (s.vector d) (r.map embed) (s.block a)) :=
  (h.block_highest d).layers R p s.block_brackets (h.vector_row m)

end QINilpotent.PaperII.OrthogonalModel
