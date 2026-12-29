module

public import QINilpotent.PaperI.UpperFactors.Sum

/-! The old bounds suffice for all moments in the random linear combinations. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [SFinite ν] [FiniteDimensional ℝ U]
include H sys raw list W
local notation "∂₀" => letter H v
local notation "M₀" => observe ν σ e d sys.R.third
local notation "read₀" => sys.R.source e ν σ
local notation "Good₀" => High (Square μ) (ν.map e.exp.symm)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L] in
theorem Trial.anchored : BoxCost (2+2+2) (sample σ (Traces.anchored sys.R.third.field)) :=
  Traces.third_box_at H v list sys.toSystem (fun j => (W.len j).2)
    (Boxes.of_rows sys.R.first (by norm_num : (0:ℝ) ≤ 2) (W.old H v sys raw list))
      (by norm_num) le_rfl

omit [ν.IsMulRightInvariant] [ν.IsInvInvariant] [BorelSpace L] [SFinite ν]
    [FiniteDimensional ℝ U] in
theorem Trial.first_moments (l : Dual ℝ U) : Moments (read₀ l) :=
  moments_of_cost (ν.map e.exp.symm)
    ((W.old H v sys raw list l).weak ν (sample_cont σ (sys.R.regular l).continuous))

omit [ν.IsInvInvariant] [BorelSpace L] in
theorem Trial.central_moments (j : Axis ι κ Λ) : Moments (∂₀ j M₀) := by
  have b := (W.anchored H v sys raw list).weak ν (e := e)
    (sample_cont σ (Traces.anchored_cont sys.R.third.continuous))
  have k := ((moments_of_cost (ν.map e.exp.symm) b).height d).derivative (stratifiedLaw H) (i (v j))
  rw [Traces.anchored_derivative ν σ _ sys.R.third.continuous _ _] at k
  exact k

end QINilpotent.PaperI.Upper
