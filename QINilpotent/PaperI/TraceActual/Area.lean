module

public import QINilpotent.PaperI.TraceActual.Field

/-! The affine estimate covers full first products on spatial arms. The doubled estimate covers the non-affine product on time, even in hidden coordinates. -/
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

variable [IsProbabilityMeasure μ]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    (ν : Measure F.G) [IsHaarMeasure ν]

include b

theorem spatial_area (j : κ) (l k : Dual ℝ U) :
    Paid F.e ν σ μ 1 (fun g ω =>
      l (tr.R.f g ω) * k ((tr.B (some j)).v (tr.R.P.shift g ω))) := by
  let h := tr.equations (some j)
  have he := (A.field F v b ν l).product (h.speed_poly k)
  apply tr.R.product_paid l (h.speed_poly k) (h.speed_ae k) (hc := fun n =>
    ((((tr.R.regular l).sample σ n).smul (continuous_const (y := ((2^n:ℝ)^(1:ℝ))⁻¹))).product
      (shifted_regular σ tr.R.P tr.R.strong (h.speed_poly k).all n)).continuous)
  unfold withShifts at he
  convert he using 1
  apply paired_congr
  intro n g
  rw [tr.rows]
  rfl

theorem temporal_area (l k : Dual ℝ U) :
    Paid F.e ν σ μ 0 (fun g ω =>
      l (tr.R.f g ω) * k ((tr.B none).v (tr.R.P.shift g ω))) := by
  obtain ⟨α,h⟩ := E.row k
  have he := (A.field F v b ν l).doubled none rfl h (A.in_list none)
  refine ⟨_,area_cont (σ := σ) (tr.equations none) l k,
    fun n g => area_ae _ l k n g,?_⟩
  rw [atHeight_id]
  convert he.high using 1
  apply paired_congr
  intro n g
  rw [tr.rows,A.speed_eq F v tr none h]
  rfl

end Plan

end QINilpotent.PaperI.Traces
