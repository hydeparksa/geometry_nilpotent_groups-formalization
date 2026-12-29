module

public import QINilpotent.PaperI.ThresholdStrips.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! One compact phase group suffices for every width. By taking the orbit closure, the horizontal translations are dense by construction. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Phase
variable (R : ℕ → ℝ)

noncomputable abbrev turn := 2 * Real.pi
scoped instance turn_pos : Fact (0 < turn) := ⟨by unfold turn; positivity⟩
abbrev Angle := AddCircle turn

noncomputable def wind : ℝ →+ (ℕ → Angle) where
  toFun t i := ↑(t / R i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

noncomputable def group : AddSubgroup (ℕ → Angle) :=
  (wind R).range.topologicalClosure

noncomputable abbrev G := ↥(group R)

instance countableTopology : SecondCountableTopology (G R) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance compact : CompactSpace (G R) :=
  isCompact_iff_compactSpace.mp (wind R).range.isClosed_topologicalClosure.isCompact

noncomputable def line : ℝ →+ G R :=
  (AddSubgroup.inclusion (wind R).range.le_topologicalClosure).comp (wind R).rangeRestrict

theorem line_apply (x : ℝ) (i : ℕ) : (line R x).val i = ↑(x/R i) := rfl

theorem cont : Continuous (line R) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    (AddCircle.continuous_mk' _).comp (continuous_id.div_const (R i))

theorem dense : DenseRange (line R) := by
  intro z
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change z.val ∈ closure (Subtype.val '' range (line R))
  rw [← range_comp]
  exact z.property

noncomputable def law : Measure (G R) := addHaarMeasure ⊤

instance prob : IsProbabilityMeasure (law R) :=
  ⟨addHaarMeasure_self (G := G R) (K₀ := ⊤)⟩

instance haar : (law R).IsAddHaarMeasure := by unfold law; infer_instance

theorem translate (t : ℝ) :
    MeasurePreserving (fun z => z + line R t) (law R) (law R) :=
  measurePreserving_add_right _ _

theorem reflect : MeasurePreserving Neg.neg (law R) (law R) := by
  let f : G R →+ G R := ⟨⟨Neg.neg,neg_zero⟩,fun x y => neg_add x y⟩
  exact AddMonoidHom.measurePreserving (f := f) continuous_neg
    (fun z => ⟨-z,neg_neg z⟩) rfl

end Phase

end Threshold.Strips

end QINilpotent.PaperI
