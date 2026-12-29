module

public import QINilpotent.PaperI.EstimateTime.System

/-! The heat equation as a row on real weak pairings. When the time
letter is omitted the temporal term is identically zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c)
    (A : GradedScale e) (v : Basis ι ℝ V)
    (T : Letters ι) (hv : ∀ j r, A.act r (i (v j)) = r^T.weight j • i (v j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → L} {u : Family e μ} {W : Raw L Ω}

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem letter_onD (law : smoothLaw e) (j : ι) :
    onD law X μ (FreeAlgebra.ι ℝ j) = D law (X j) :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def clockField (law : smoothLaw e) (X : ι → L) (u : Family e μ) :
    Option ι → Family e μ
  | none => 0
  | some j => D law (X j) u

noncomputable def laplaceField (law : smoothLaw e) (X : ι → L) (u : Family e μ)
    (s : Finset ι) : Family e μ :=
  ∑ j ∈ s, (D law (X j)^2) u

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem Letters.heat_onD (law : smoothLaw e) :
    onD law X μ T.heat u = clockField law X u T.clock + laplaceField law X u T.space := by
  have t : onD law X μ (temporalOp T.clock) u = clockField law X u T.clock := by
    cases T.clock with
    | none => rw [temporalOp,map_zero,LinearMap.zero_apply,clockField]
    | some j => rw [temporalOp,letter_onD,clockField]
  rw [heat,laplace,map_add,LinearMap.add_apply,t,_root_.map_sum,LinearMap.sum_apply]
  simp only [map_pow,letter_onD,laplaceField]

omit [MeasurableSpace L] [BorelSpace L] in
theorem Letters.heat_realised (hu : Realised u W) :
    Realised (clockField H.central.smooth X u T.clock +
      laplaceField H.central.smooth X u T.space)
      (applied H.central (fun _ => X) (adj T.heat) W) := by
  have h := onD_realised H.central X hu T.heat
  rw [T.heat_onD H.central.smooth] at h
  exact h

omit [MeasurableSpace L] [BorelSpace L] in
theorem power_realised (hu : Realised u W) (j : ι) (k : ℕ) :
    Realised ((D H.central.smooth (X j)^k) u)
      (applied H.central (fun _ => X) (adj ((FreeAlgebra.ι ℝ j)^k)) W) := by
  have h := onD_realised H.central X hu ((FreeAlgebra.ι ℝ j)^k)
  rw [map_pow,letter_onD H.central.smooth] at h
  exact h

end Heat

end QINilpotent.PaperI.Estimates
