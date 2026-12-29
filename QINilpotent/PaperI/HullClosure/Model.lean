module

public import QINilpotent.PaperI.HullClosure.System

/-! Values on a countable dense sequence suffice to realise the compact family in any prescribed universe. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

open Geometry

universe u

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} (T : Family e d B R)

namespace Family

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem compactSpace : CompactSpace T.carrier := isCompact_iff_compactSpace.mp T.compact

theorem countable [FiniteDimensional ℝ M] : SecondCountableTopology T.carrier :=
  second_countable T.law T.out T.fits T.compact

theorem model [FiniteDimensional ℝ M] :
    ∃ (Ω : Type u) (_ : TopologicalSpace Ω), CompactSpace Ω ∧ T2Space Ω ∧
      SecondCountableTopology Ω ∧ Nonempty (Ω ≃ₜ T.carrier) := by
  let _ := T.compactSpace
  let _ := T.countable
  let _ := e.exp.symm.secondCountableTopology
  let _ := d.exp.t2Space
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let b := (Module.finBasis ℝ M).equivFun.toContinuousLinearEquiv.toHomeomorph
  let p := fun f : T.carrier => fun n : ℕ => b (d.exp.symm (f.val (a n)))
  have hp : Continuous p := continuous_pi fun _ =>
    b.continuous.comp (d.exp.symm.continuous.comp ((continuous_apply _).comp continuous_subtypeVal))
  have hi : Function.Injective p := by
    intro f g h
    apply Subtype.ext
    apply ha.equalizer (continuous_map T.law T.out T.fits f)
      (continuous_map T.law T.out T.fits g)
    exact funext fun n => d.exp.symm.injective (b.injective (congrFun h n))
  let t := (hp.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let j := (Homeomorph.ulift.{u} (X := ↥(range p))).trans t.symm
  exact ⟨_,_,j.symm.compactSpace,j.symm.t2Space,j.secondCountableTopology,⟨j⟩⟩

end Family

end QINilpotent.PaperI.Hull
