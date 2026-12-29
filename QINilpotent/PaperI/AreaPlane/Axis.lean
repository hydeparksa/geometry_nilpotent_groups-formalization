module

public import QINilpotent.PaperI.LoopDefect.Marks
public import QINilpotent.PaperII.Graph.Flat

/-! A commuting pair factors through the two generator coordinates of the free list. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {π : G →* A} {Y Z : M}


theorem axis_commute (law : smoothLaw d) (comm : d.ad Y Z = 0) (t s : ℝ) :
    Commute (d.exp (t • Y)) (d.exp (s • Z)) := by
  let _ := d.exp.symm.isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric A
  exact Graph.commute_smul law comm t s

noncomputable def axis (d : ExpChart A M) (j : Bool) (X : M) : G →* A where
  toFun g := d.exp (coord H v j g • X)
  map_one' := by
    have h := Loops.coord_mul H v j 1 1
    rw [one_mul] at h
    rw [show coord H v j 1 = 0 from (add_left_cancel ((add_zero _).trans h)).symm,
      zero_smul,d.zero]
  map_mul' := fun g k => by rw [Loops.coord_mul,d.line]

omit [IsTopologicalGroup A] in
theorem axis_cont (d : ExpChart A M) (j : Bool) (X : M) :
    Continuous (axis H v d j X) :=
  d.exp.continuous.comp ((coord_continuous H v j).smul continuous_const)

omit [IsTopologicalGroup A] in
theorem axis_step (d : ExpChart A M) (j : Bool) (X : M) (k : Bool) (t : ℝ) :
    axis H v d j X (e.exp (t • i (v k))) = d.exp (t • (if k = j then X else 0)) := by
  change d.exp (coord H v j _ • X) = _
  rw [Loops.coord_step]
  by_cases h : k = j
  · simp [h]
  simp [h,Ne.symm h]

theorem axes (law : smoothLaw d) (comm : d.ad Y Z = 0)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • cond j Z Y)) (g : G) :
    π g = axis H v d false Y g * axis H v d true Z g := by
  refine travel_induction H v (P := fun g =>
    π g = axis H v d false Y g * axis H v d true Z g) (by simp) ?_ g
  intro k hk j t
  rw [map_mul,hk,map_mul,map_mul,phys,axis_step,axis_step]
  cases j
  · have hh : Commute (d.exp (t • Y)) (axis H v d true Z k) :=
      axis_commute law comm t _
    simp [d.zero,mul_assoc,hh.eq]
  simp [d.zero,mul_assoc]

end QINilpotent.PaperI.Areas
