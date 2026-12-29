module

public import QINilpotent.PaperI.TraceCloser.Pairs

/-! The mixed readings have every positive power on the full list. The marked quadratic uses the measured power only on the complementary strip. -/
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

universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)
variable (z : Schedule (regularCost T E.D (costs E.u)))

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
include b FR zero

theorem close_costs : CloseCosts σ tr.R B z :=
  ⟨A.le,A.common F v tr b (by rw [A.depth_zero FR zero]; linarith [z.common]),
    A.regular F v tr b z.reg,
    A.priced F v tr b (A.mixed_full FR zero z.mixed) z.mixed.le⟩

theorem second_defect {x : U} (hx : x ∈ B) :
    Returns.DefectCost σ (action S (F.hom E.C E.bound (v.constr ℝ A.list))) (tr.R.second x).field z.c := by
  have m := A.close_costs F v tr b FR zero z
  refine pair_defect F.H v b tr.marking ?_ (m.pair hx)
  rintro (_|j)
  · rw [show A.list none = A.Z from rfl,E.zero _ A.derived,map_zero]
    intro K _
    exact CostOn.zero.congr fun n g _ => by
      apply Lp.ext
      exact (Lp.coeFn_zero _ _ _).trans (tr.R.row_ae 0 _).symm
  exact m.mixed.raise (by change z.h ≤ z.c-1; linarith [z.one]) _
    (mixed_row T B hx (A.marked j))

end Plan

end QINilpotent.PaperI.Traces
