module

public import QINilpotent.PaperI.AreaCritical.Balance
public import QINilpotent.PaperI.EstimatePerturb.Height

/-! The vertical derivative has arbitrary square tests, and pairing a vertical increment with a horizontal velocity uses square times maximal on boxes. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}


variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} {S₀ : Action G (Hilbert μ)}
    {x₀ y y₀ : Hilbert μ} {g f₀ g₀ : G → Hilbert μ}
variable (k : Vertical e ν σ S S₀ Y Z s f f₀ x y)
    (j : Vertical e ν σ S S₀ Y Z s g g₀ x₀ y₀)
    (I : Letter e σ S Y a) (I₀ : Letter e σ S₀ Y a) (J : Letter e σ S Z (2*s))
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] (law : smoothLaw e)
variable [MeasurableSpace L] (ρ : Measure L)

omit [FiniteDimensional ℝ L] in
include k J in
theorem Vertical.first : Tested (Square μ) ρ 0
    (D law Z (atHeight s (paired ν (sample σ f) (fun n => (k.full n).continuous)))) := by
  have hh := (k.square.tested (e := e) ρ k.normal).derivative law (squareCosts μ) Z
  have hc := (regular_base (k.normal 0)).continuous
  rw [normalised_pair σ s hc,← atHeight_D] at hh
  have uv := paired_derivative (ν := ν) (X := Z) law (fun n => (k.axis n).continuous)
    (U := fun _ _ => 0) (fun _ => continuous_const) (fun n => k.axis_zero J n)
  rw [paired_zero] at uv
  have eq := paired_sub (e := e) (ν := ν) (fun n => (k.full n).continuous)
    (fun n => (k.axis n).continuous)
  change paired ν (sample σ (f - f₀)) (sample_cont σ hc) = _ at eq
  rw [eq,map_sub,uv,sub_zero] at hh
  exact hh

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant] in
include k in
theorem Vertical.actual {T : Action G (Hilbert μ)} (P : Spatial T) (hs : T.Strong) (hx : All x₀)
    (hm : MaximalBoxes ν (shifted σ T x₀)) :
    Tested (e := e) (Square μ) ρ 0
      (atHeight s (mixed ν σ P hs k.regular hx)) := by
  rw [mixed_normal P hs k.regular hx k.normal]
  exact k.square.product ρ hm k.normal (shifted_regular σ P hs hx)

omit [FiniteDimensional ℝ L] in
include k j J law in
theorem Vertical.time (hs : 0 < s) (ha : s < a) :
    Tested (e := e) (Square μ) ρ 0
      (atHeight (a-s) (mixed ν σ J.spatial J.strong k.regular j.other.all)) := by
  obtain ⟨d,hd,hl⟩ := exists_between (by linarith : 2*s < a+s)
  have he : 1 < d/(2*s) := (one_lt_div (by positivity)).mpr hd
  have fx := k.fresh J hs
  have fy := j.fresh J hs
  have r := J.flow.area_cost k.other j.other fx fy he (by linarith)
  have h := J.area k.other.all j.other.all k.delta k.cost fy r
    (d := d) (by linarith) (mul_div_cancel₀ _ (by positivity : 2*s ≠ 0)).le
  have hc := shifted_regular σ J.spatial J.strong (show All y₀ from j.other.all)
  exact h.strict ν law (fun n => ((k.regular n).product (hc n)).continuous)
    (d := a-s) (by linarith) ρ

end QINilpotent.PaperI.Areas
