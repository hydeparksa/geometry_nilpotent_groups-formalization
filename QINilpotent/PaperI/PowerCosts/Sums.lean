module

public import QINilpotent.PaperI.PowerCosts.Fields

/-! Finite tensor expansions and increases of height preserve the square estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {d d' : ℝ} {F K : G → Ω → ℝ}

namespace Paid

theorem sub (h : Paid e ν σ μ d F) (k : Paid e ν σ μ d K) :
    Paid e ν σ μ d (fun g ω => F g ω - K g ω) :=
  (h.add (k.mul (-1))).congr fun g ω => by ring

theorem higher (h : Paid e ν σ μ d F) (le : d ≤ d') : Paid e ν σ μ d' F := by
  obtain ⟨A,hc,he,ha⟩ := h
  exact ⟨A,hc,he,ha.higher le⟩

theorem of_zero (he : ∀ g ω, F g ω = 0) : Paid e ν σ μ d F :=
  zero.congr fun g ω => (he g ω).symm

theorem sum {ι : Type*} (s : Finset ι) {U : ι → G → Ω → ℝ}
    (h : ∀ j ∈ s, Paid e ν σ μ d (U j)) :
    Paid e ν σ μ d (fun g ω => ∑ j ∈ s, U j g ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_zero fun _ _ => Finset.sum_empty
  | insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).add
      (ih fun k hks => h k (Finset.mem_insert_of_mem hks))).congr fun _ _ =>
        by rw [Finset.sum_insert hj]

theorem all {ι : Type*} [Fintype ι] {U : ι → G → Ω → ℝ}
    (h : ∀ j, Paid e ν σ μ d (U j)) :
    Paid e ν σ μ d (fun g ω => ∑ j, U j g ω) :=
  sum _ fun j _ => h j

theorem of_varies (v : Varies μ F)
    (h : High (Square μ) (ν.map e.exp.symm) (observe ν σ e d v)) :
    Paid e ν σ μ d F := ⟨_,sample_cont σ v.continuous,fun _ _ => v.ae _,h⟩

end Paid

end QINilpotent.PaperI.Powers
