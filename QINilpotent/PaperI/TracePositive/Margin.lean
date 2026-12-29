module

public import QINilpotent.PaperI.TracePlan.Costs

/-! There is a strict margin below every positive depth. At depth zero every positive margin works. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops


structure Margin (d s : ℝ) : Prop where
  time : d/2 < s
  space : 1/2 < s ∨ (3+d)/4+d < 1+s

theorem improve {d : ℝ} (hd : 0 < d) : ∃ s < d, Margin d s := by
  rcases le_or_gt d (1/2) with h|h
  · obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (show d/2 < d by linarith)
      (show (3+d)/4+d-1 < d by linarith))
    exact ⟨s,hs',⟨(max_lt_iff.mp hs).1,Or.inr (by linarith [(max_lt_iff.mp hs).2])⟩⟩
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (show d/2 < d by linarith) h)
  exact ⟨s,hs',⟨(max_lt_iff.mp hs).1,Or.inl (max_lt_iff.mp hs).2⟩⟩

theorem Margin.of_zero {s : ℝ} (hs : 0 < s) : Margin 0 s :=
  ⟨by linarith,Or.inr (by linarith)⟩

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

theorem positive (h : Margin (E.depth B A.Z) s) : 0 < s := by
  linarith [h.time,E.depth_nonneg B A.Z]

theorem time_gap (h : Margin (E.depth B A.Z) s) : E.time A.Z < s := by
  linarith [h.time,E.time_le B A.Z]

end Plan

end QINilpotent.PaperI.Traces
