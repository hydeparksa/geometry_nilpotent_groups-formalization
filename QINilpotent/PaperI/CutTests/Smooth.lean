module

public import QINilpotent.PaperI.CutFlow.Closed
public import QINilpotent.Common.Profile
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Smooth test vectors, translation and the weak derivative convention. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action

def Strong (S : Action G E) := ∀ x : E, Continuous fun g => S.T g x

def Smooth (S : Action G E) (e : ExpChart G L) (x : E) :=
  smooth e (fun g => S.T g x)

noncomputable def D (S : Action G E) (e : ExpChart G L) (a : L) (x : E) :=
  field e a (fun g => S.T g x) 1

def HasD (S : Action G E) (e : ExpChart G L) (a : L) (x y : E) : Prop :=
  HasDerivAt (fun t : ℝ => S.T (e.exp (t • a)) x) y 0

omit [IsTopologicalGroup G] in
theorem Smooth.hasD (law : smoothLaw e) {x : E} (h : S.Smooth e x) (a : L) :
    S.HasD e a x (S.D e a x) := by
  simpa only [HasD, D, one_mul] using field_zero law (show smooth e _ from h) 1 a

omit [IsTopologicalGroup G] in
theorem Smooth.shift (law : smoothLaw e) {x : E} (h : S.Smooth e x) (g : G) :
    S.Smooth e (S.T g x) := by
  have hh := law.right (show smooth e _ from h) g
  simpa only [Smooth, S.mul] using hh

omit [IsTopologicalGroup G] in
theorem Smooth.inverse (law : smoothLaw e) {x : E} (h : S.Smooth e x) (a : L) :
    HasDerivAt (fun t : ℝ => S.T (e.exp (t • a))⁻¹ x) (-S.D e a x) 0 := by
  have hh : HasDerivAt (fun t : ℝ => S.T (e.exp (t • a)) x) (S.D e a x) (-(0 : ℝ)) := by
    rw [neg_zero]
    exact h.hasD law _
  simpa only [Function.comp_def,neg_smul,e.neg,one_smul] using
    hh.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg

end Action

end QINilpotent.PaperI.Cuts
