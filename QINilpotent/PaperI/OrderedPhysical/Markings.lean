module

public import QINilpotent.PaperI.OrderedPure.Recover

/-! The Y letter and the individual passive lines suffice for both
exclusions. Extra radical letters may be retained by using the general
FrameList interface. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

abbrev LocalIndex := Option (Miss F ⊕ Have F)
abbrev PureIndex (r : ι) := Option (Option (Rest r))

noncomputable def localList : FrameList F (LocalIndex F) where
  mark
    | none => F.d
    | some (.inl j) => F.e j
    | some (.inr l) => square F l
  x j := some (.inl j)
  p l := some (.inr l)
  y := none
  section_eq _ := rfl
  square_eq _ := rfl
  unit_eq := rfl
  cover a := by
    rcases a with _|j|l
    · exact .inl (first_le_radical T F.passive)
    · exact .inr ⟨j,rfl⟩
    exact .inl (square_radical F l)

def pureList (r : ι) : PureList r (PureIndex r) where
  x := some none
  p j := some (some j)
  y := none
  cover a := by
    rcases a with _|_|j
    · exact .inr (.inl rfl)
    · exact .inl rfl
    exact .inr (.inr ⟨j,rfl⟩)

noncomputable def pureMarks (r : ι) : PureIndex r → U
  | none => F.d
  | some none => F.e r
  | some (some j) => square F j

theorem pure_mark (r : ι) : (pureList r).mark F (pureMarks F r) :=
  ⟨rfl,rfl,fun _ => rfl⟩

end Ordered

end QINilpotent.PaperI
