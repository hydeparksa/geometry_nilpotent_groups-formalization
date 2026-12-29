module

public import QINilpotent.PaperII.SymmetricModel.Line

/-! Paper II §13, split:layers for twice the first coordinate. The extra letter is the rank-one operator attached to the highest line. -/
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
variable [CharZero K] (d : 3 ≤ Fintype.card I)

theorem Line.square_highest (h : Line s r a 2) :
    PeriodicModel.Highest (s.symmetric d) r (s.tensor a a) where
  ordinary := h.ordinary
  regular := h.regular
  marked := h.marked
  mem := s.mem_traceless.mpr ⟨s.reflect_tensor a a,(s.trace_tensor a a).trans (h.null two_ne_zero)⟩
  ne := s.tensor_ne h.ne
  high i := by rw [s.tensor_lie (h.opposite i),h.high,s.tensor_zero,s.zero_tensor,add_zero]
  weight i := by
    rw [s.tensor_weight (h.toral i) (h.weight i),mul_neg,mul_div_cancel₀ _ two_ne_zero]

include d in
theorem Line.square_row (h : Line s r a 2) (m : Row A o 1) : ExactRow r (s.tensor a a) := by
  intro i e
  rw [m i e,iter_step,show 1 = 0+1 from rfl,iter_step,iter_zero]
  refine ⟨s.tensor_double (h.letter i) (h.null two_ne_zero),?_⟩
  rw [← lie_skew,neg_ne_zero]
  exact (h.square_highest d).lowered e

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [IsAlgClosed K]

theorem symmetric_layers (R : Realisation V A o) (p : R.Independent)
    (h : Line s r a 2) (m : Row A o 1) :
    Nonempty (Layers (s.symmetric d) r (s.tensor a a)) :=
  (h.square_highest d).layers R p s.brackets (h.square_row d m)

end QINilpotent.PaperII.OrthogonalModel
