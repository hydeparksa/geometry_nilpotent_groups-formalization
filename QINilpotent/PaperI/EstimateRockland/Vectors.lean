module

public import QINilpotent.PaperI.EstimateRockland.Representation

/-! Differentiate the orbit of a smooth vector in a left invariant frame.
This identifies the orbit of each derivative and proves it is smooth. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace Unitary
attribute [local instance] InnerProductSpace.complexToReal
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : Unitary G E)

noncomputable def realAction (g : G) : E →L[ℝ] E :=
  (π.act g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

def vectors (e : ExpChart G L) : Submodule ℝ E where
  carrier := {x | smooth e (fun g => π.act g x)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun l => π.act (e.exp l) 0)
    simp only [map_zero]
    exact contDiff_const
  add_mem' {x y} h k := by
    change ContDiff ℝ ∞ (fun l => π.act (e.exp l) (x+y))
    simp only [map_add]
    exact ContDiff.add h k
  smul_mem' r x h := by
    change ContDiff ℝ ∞ (fun l => π.realAction (e.exp l) (r • x))
    simp only [map_smul]
    exact ContDiff.smul contDiff_const h

variable (law : smoothLaw e)

theorem orbit_smooth (x : π.vectors e) : smooth e (fun g => π.act g x.val) := x.property

include law in
theorem line_derivative (v : L) (x : π.vectors e) :
    HasDerivAt (fun t : ℝ => π.act (e.exp (t • v)) x.val)
      (field e v (fun g => π.act g x.val) 1) 0 := by
  simpa only [one_mul] using field_zero law (π.orbit_smooth x) 1 v

include law in
theorem orbit_derivative (v : L) (x : π.vectors e) (g : G) :
    π.act g (field e v (fun y => π.act y x.val) 1) =
      field e v (fun y => π.act y x.val) g := by
  have h := (π.realAction g).hasFDerivAt.comp_hasDerivAt 0 (π.line_derivative law v x)
  have k := field_zero law (π.orbit_smooth x) g v
  simp only [π.mul] at k
  exact h.unique k

noncomputable def derived (v : L) : End ℝ (π.vectors e) where
  toFun x := ⟨field e v (fun g => π.act g x.val) 1,by
    change smooth e (fun g => π.act g (field e v (fun g => π.act g x.val) 1))
    simp_rw [π.orbit_derivative law v x]
    exact (π.orbit_smooth x).field law v⟩
  map_add' x y := by
    apply Subtype.ext
    have d := π.line_derivative law v (x+y)
    refine d.unique (((π.line_derivative law v x).add
      (π.line_derivative law v y)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact (π.act _).map_add _ _
  map_smul' r x := by
    apply Subtype.ext
    have d := π.line_derivative law v (r • x)
    refine d.unique (((π.line_derivative law v x).const_smul r).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
    exact (π.realAction _).map_smul _ _

end Unitary

end QINilpotent.PaperI.Estimates
