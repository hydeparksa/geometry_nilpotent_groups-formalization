module

public import QINilpotent.PaperI.AreaTruncation.Decomposition

/-! Transferring the mixed product. The derivative absorbs two powers and the absolute sum needs a single cancellation. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]

theorem Letter.stationary_derivative (I : Letter e σ S X 2) (law : smoothLaw e)
    (hp : ∀ n : ℕ, HasLine e S X (p n) (d n)) :
    D law X (stationary ν σ I.strong (twice p)) = stationary ν σ I.strong d := by
  apply paired_derivative
  intro n g
  have hh := I.normalised_derivative 2 (hp n).velocity n g
  simp only [normalised,sample,shifted,show (2:ℝ)-2=0 by norm_num,Real.rpow_zero,one_smul,
    Real.rpow_two] at hh
  simp only [shifted,twice,map_smul]
  exact hh

omit [IsTopologicalGroup G] [SFinite ν] [IsMulRightInvariant ν] in
theorem stationary_sub (hs : S.Strong) (p d : ℕ → Hilbert μ) :
    stationary (e := e) ν σ hs (fun n => p n - d n) =
      stationary ν σ hs p - stationary ν σ hs d := by
  rw [stationary,stationary,stationary,← paired_sub]
  exact paired_congr fun _ _ => map_sub _ _ _

variable [IsProbabilityMeasure μ] [IsInvInvariant ν] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C r : ℝ} (I : Letter e σ S X 2) (t : Shrinks σ e C r) (law : smoothLaw e)

omit [SFinite ν] [IsMulRightInvariant ν] in
include t law in
theorem Absolute.tested (hs : S.Strong) (P : Spatial S) (hp : Absolute p) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (stationary ν σ hs (prefixSum p)) := by
  obtain ⟨U,hU,b⟩ := hp.bound
  exact t.tested_truncated hs P law inferInstance hp.all hU b

namespace ReturnWindow
variable (h : ReturnWindow e S X 2 1 x p d) (k : ReturnWindow e S X 2 1 y q b)
include h k

include t law

theorem stationary_product :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (stationary ν σ I.strong (fun n => product (p n) y)) := by
  have he := I.stationary_derivative (ν := ν) law (h.mixed_prefix k I.spatial I.strong)
  rw [stationary_sub] at he
  rw [eq_add_of_sub_eq he.symm]
  have hs := t.tested_all I.strong I.spatial law (ν := ν) inferInstance (h.mixed_square k).raw
  exact ((hs.derivative law (squareCosts μ) X).mono zero_le_one).add (squareCosts μ)
    ((h.absolute k).tested t law I.strong I.spatial)

end ReturnWindow

end QINilpotent.PaperI.Areas
