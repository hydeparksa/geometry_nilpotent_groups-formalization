module

public import QINilpotent.PaperI.AreaCritical.Tests

/-! Paper I §16, the critical area estimate in curl form. The assertion holds before antisymmetrising the coefficient tensor. -/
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

variable [IsInvInvariant ν] [MeasurableSpace L] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C q : ℝ} (t : Shrinks σ e C q)

include k j I I₀ J t in
set_option maxHeartbeats 800000 in
theorem Vertical.critical (hs : 0 < s) (ha : s < a) :
    Tested (Square μ) (ν.map e.exp.symm) 0
      (D law Z (atHeight s (mixed ν σ I.spatial I.strong k.full j.moments.all)) -
        D law Y (atHeight (a-s) (mixed ν σ I.spatial I.strong k.full j.other.all))) := by
  let ρ := ν.map e.exp.symm
  have hm := k.actual (e := e) ρ I.spatial I.strong (show All x₀ from j.moments.all)
    (maximal_shifted I.spatial I.strong t law j.moments)
  have hn := j.actual (e := e) ρ I₀.spatial I₀.strong (show All x from k.moments.all)
    (maximal_shifted I₀.spatial I₀.strong t law k.moments)
  have ht := k.time j J law ρ hs ha
  have hv := ((hm.derivative law (squareCosts μ) Z).sub (squareCosts μ)
    (ht.derivative law (squareCosts μ) Y)).sub (squareCosts μ)
      (hn.derivative law (squareCosts μ) Z)
  erw [mixed_sub I.spatial I.strong k.full k.axis (show All x₀ from j.moments.all) k.regular,
    mixed_sub I.spatial I.strong k.full k.axis (show All y₀ from j.other.all) k.regular,
    atHeight_sub,atHeight_sub,map_sub,map_sub] at hv
  have he := k.balance j I I₀ J law
  convert hv using 1
  erw [sub_eq_add_neg _ (D law Z (atHeight s (mixed ν σ I₀.spatial I₀.strong j.regular k.moments.all))),← he]
  abel

end QINilpotent.PaperI.Areas
