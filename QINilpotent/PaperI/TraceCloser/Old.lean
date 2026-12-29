module

public import QINilpotent.PaperI.TraceCloser.Schedule

/-! The old bound for drift is quadratic. On the spatial letters integrate the marked equation, and on the time letter apply the original derived estimate. -/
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

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

include b in
theorem old_second (x : U) (hr : 2 < r) :
    HalfArms σ F.e (fun j => F.i (v j)) r (tr.R.second x).field := by
  rintro (_|j)
  · have I : Letter F.e σ _ (F.i (v none)) 2 := b.letter tr.R.strong tr.R.P none
    have hh := (E.run_second F v A.list tr none x).mpr (E.base x A.Z A.derived).1
    refine ((ray_arm (tr.R.second x).regular hh).half I.nonneg
      ((mul_one _).le.trans hr.le)).congr ?_
    intro n t _
    rw [sample,I.dilation]
  have I : Letter F.e σ _ (F.i (v (some j))) 1 :=
    b.letter tr.R.strong tr.R.P (some j)
  let h := tr.equations (some j)
  have he := unmarked_cost h I (A.measured F v tr b) x (ordinary_pair f x)
    (A.raw F v tr b) zero_le_one zero_lt_one (by norm_num)
  exact second_half I h x he (by linarith)
    ((E.run_ray F v A.list tr (some j)).mpr (E.raw _ _)) (by linarith)

omit [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem little (x : U) :
    LittleRay F.e (F.i (v none)) (fun g p => size p ((tr.R.second x).field g)) := by
  intro ε hε
  simp only [tr.secondary,Function.comp_apply,F.letter]
  exact (E.base x A.Z A.derived).2 ε hε

end Plan

end QINilpotent.PaperI.Traces
