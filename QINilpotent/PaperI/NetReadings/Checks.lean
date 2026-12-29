module

public import QINilpotent.PaperI.NetTests.Relation

/-! The two uniform comparisons needed at each output degree. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {S : Submodule ℝ L} {E : Type*} [NormedAddCommGroup E]
    {y : List V → E} {k : ℕ} {ρ R B B' : ℝ}

structure Checks (S : Submodule ℝ L) (y : List V → E) (k : ℕ) (ρ B : ℝ) : Prop where
  equal : ∀ w v, Fits k ρ w → Fits k ρ v → wordPoint H w = wordPoint H v → ‖y w - y v‖ ≤ B
  cubic : ∀ w, Fits k ρ w → e.exp.symm (wordPoint H w) ∈ S → ‖y w‖ ≤ B

variable {H}

omit [FiniteDimensional ℝ V] in
theorem Checks.mono {j : ℕ} (h : Checks H S y k ρ B)
    (hj : j ≤ k) (hr : R ≤ ρ) (hb : B ≤ B') : Checks H S y j R B' := by
  have le (w : List V) (hw : Fits j R w) : Fits k ρ w := ⟨hw.1.trans hj,hw.2.trans hr⟩
  exact ⟨fun w v hw hv he => (h.equal w v (le w hw) (le v hv) he).trans hb,
    fun w hw he => (h.cubic w (le w hw) he).trans hb⟩

end QINilpotent.PaperI.Geometry
