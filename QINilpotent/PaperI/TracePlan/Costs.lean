module

public import QINilpotent.PaperI.TracePlan.Data

/-! The initial exponents from the flag, the strict bound on regular rows, and the fresh spatial bounds on the full list. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)


theorem fresh (h : E.budget B X t) (ht : 0 ≤ t) (j : κ) :
    OnArm F.e tr.R (F.i (v (some j))) 1 X t := by
  intro l hl
  rw [div_one]
  exact (E.run_ray F v A.list tr _).mpr
    (E.budget_ray h ht hl (A.inside j).1 (A.marked j))

include b

theorem raw : Boxes μ σ 1 tr.R.f :=
  E.run_full F v A.list tr b A.admissible

theorem measured [Fintype ι] :
    Loops.Measured σ tr.R (Coordinates.frame f) (fee f 1) :=
  E.run_measured F v A.list tr b A.admissible

theorem priced (h : E.Full B A.Z X t) (ht : 0 ≤ t) :
    OnBox σ tr.R X t := by
  refine E.run_box F v A.list tr b ?_
  rintro l hl (_|j)
  · exact ⟨_,(mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).le,h.time _ hl⟩
  exact ⟨_,(one_mul _).le,E.budget_ray h.spatial ht hl (A.inside j).1 (A.marked j)⟩

theorem regular [Fintype ι] (ht : regularCost T E.D (costs E.u) < t) :
    OnBox σ tr.R (radical T).dualAnnihilator t :=
  E.run_regular F v A.list tr b A.admissible (E.strict.whole.1.trans ht.le) (E.regular ht)

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

theorem common (ht : (3+E.depth B A.Z)/4 < t) : OnBox σ tr.R T.common.dualAnnihilator t :=
  A.priced F v tr b (E.time1 A.le A.derived ht) (by linarith [E.depth_nonneg B A.Z])

theorem common_left (ht : (3+E.depth B A.Z)/4 < t) :
    OnBox σ tr.R (outer T B ⊔ (radical T).dualAnnihilator) t :=
  (A.common F v tr b ht).sub (sup_le common_outer
    (Submodule.dualAnnihilator_anti (T.common_le_first.trans (first_le_radical T))))

end Plan

end QINilpotent.PaperI.Traces
