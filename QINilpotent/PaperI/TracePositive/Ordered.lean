module

public import QINilpotent.PaperI.TracePositive.Margin

/-! On the projected pair the second factor uses its fresh mixed exponent. The complementary part uses the strict exponent of the regular rows. -/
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

include b

theorem ordered_small (hp : (3+E.depth B A.Z)/4+E.depth B A.Z < 1+s)
    (ht : regularCost T E.D (costs E.u)+(1+E.depth B A.Z)/2 < 1+s)
    {x : U} (hx : x ∈ B) (j : κ) :
    ordered T x ∈ integrals F.e σ tr.R (F.i (v (some j))) 1 (1+s) := by
  have hd := E.mixed_le B A.Z
  obtain ⟨p,hp,hp'⟩ := exists_between
    (show (3+E.depth B A.Z)/4 < 1+s-E.exponent B (mixed T B) by linarith)
  obtain ⟨h,hh,hh'⟩ := exists_between
    (show E.exponent B (mixed T B) < 1+s-p by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between
    (show regularCost T E.D (costs E.u) < 1+s-(1+E.exponent B (mixed T B))/2 by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_between
    (show (1+E.exponent B (mixed T B))/2 < 1+s-t by linarith)
  have hn := E.nonneg B (mixed T B)
  have mixed := A.fresh F v tr (E.above hh) (hn.trans hh.le) j
  have side := A.fresh F v tr (E.sides A.le hu).third (by linarith) j
  exact one_sided A.le hx
    ((A.common_left F v tr b hp).integral mixed (by linarith [E.depth_nonneg B A.Z]) (by linarith))
    ((A.regular F v tr b ht).integral side (E.strict.whole.1.trans ht.le) (by linarith))

theorem ordered_positive (h : Margin (E.depth B A.Z) s) {x : U} (hx : x ∈ B) (j : κ) :
    ordered T x ∈ integrals F.e σ tr.R (F.i (v (some j))) 1 (1+s) := by
  rcases h.space with hs|hs
  · have I : Letter F.e σ _ (F.i (v (some j))) 1 :=
      b.letter tr.R.strong tr.R.P (some j)
    exact raw_ordered (A.measured F v tr b) I zero_lt_one (by linarith) x
  exact A.ordered_small F v tr b hs (by linarith [E.strict.t_lt,h.time]) hx j

end Plan

end QINilpotent.PaperI.Traces
