module

public import QINilpotent.PaperI.TraceFirst.Third

/-! Use the two spatial letters for the chosen marking and for the direction on which to return. -/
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

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option Bool) ℝ V) (x : Option Bool → L)
variable (tr : E.Run F v x) {σ : DyadicLaw F.G}
    {a h m : ℝ} (z : First.Scales a r h m)
    (b : Letters σ F.e (fun j => F.i (v j)) (First.scale a))

variable (le : radical T ≤ B) (hx : ∀ j, x j ∈ E.N)
    (inside : ∀ j, E.P (x (some j)) ∈ B)
    (mixed : E.budget B (Traces.mixed T B) h)
    (second : E.budget B (Traces.second T B) m)
    (third : E.budget B (Traces.third T B) m)

include z b hx inside
theorem first_box (price : E.budget B X t) (ht : a ≤ t) : OnBox σ tr.R X t := by
  refine E.run_box F v x tr b ?_
  rintro l hl (_|j)
  · exact ⟨1,(mul_one a).le.trans ht,E.raw _ _⟩
  exact ⟨t,(one_mul _).le,E.budget_ray price (z.positive.le.trans ht) hl (hx _) (inside j)⟩

include le mixed second third tr
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
include hν

set_option maxHeartbeats 600000 in
theorem first_list :
    RayPower e (costs E.u ((T.T (E.P (x (some false)))).flip (E.P (x none)))) (x (some true)) r ∧
    RayPower e (costs E.u ((T.T (E.P (x none))).flip (E.P (x (some false))))) (x (some true)) r := by
  have ha (j) : E.admissible (x j) (First.scale a j) := by
    refine ⟨hx _,Or.inl ?_⟩
    cases j
    · exact z.small.le
    exact le_rfl
  have q : First.Counts σ tr.R f B a m :=
    ⟨E.run_full F v x tr b ha,E.run_measured F v x tr b ha,
      E.run_regular F v x tr b ha (by norm_num) (initial_whole E.powers E.rows),
      E.first_box F v x tr z b hx inside (E.raised mixed z.inner) le_rfl,
      E.first_box F v x tr z b hx inside second z.order,
      E.first_box F v x tr z b hx inside third z.order⟩
  have fresh (j) : OnArm F.e tr.R (F.i (v (some j))) 1 (Traces.mixed T B) h := by
    intro l hl
    rw [div_one]
    exact (E.run_ray F v x tr _).mpr (E.budget_ray mixed z.nonneg hl (hx _) (inside j))
  have raw (l) : RayPower F.e (fun z p => size p (tr.R.row l z)) (F.i (v none)) 1 :=
    (E.run_ray F v x tr _).mpr (E.raw _ _)
  have he := First.second_read z F.H v tr b q le inside fresh raw hν false
  have hf := First.third_read z F.H v tr b q le inside fresh raw hν false
  have hr := z.positive.trans z.gap
  have he' := E.run_high F v x tr b (some true) hr z.high q.full hν he
  have hf' := E.run_high F v x tr b (some true) hr z.high q.full hν hf
  simpa only [First.scale,div_one] using And.intro he' hf'

end Source

end QINilpotent.PaperI.Traces
