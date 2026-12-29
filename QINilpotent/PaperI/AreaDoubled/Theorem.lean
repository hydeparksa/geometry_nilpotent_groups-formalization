module

public import QINilpotent.PaperI.AreaDoubled.Identity

/-! Paper I §4, the doubled-letter estimate. One cancelled moment suffices for the unnormalised product. -/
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
variable [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}
variable [IsInvInvariant ν] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C r : ℝ} (t : Shrinks σ e C r) (law : smoothLaw e)

include t law

omit [SFinite ν] [IsMulRightInvariant ν] in
theorem MaximalBoxes.with_square (P : Spatial S) (hs : S.Strong) (h : MaximalBoxes ν F)
    (rf : ∀ n, Regular (F n)) (hp : Squares p) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 0 (withShifts ν σ P hs F rf p hp.all) :=
  h.product _ (square_shifted P hs t law hp) rf (fun n => shifted_regular σ P hs (hp.all n) n)

theorem Letter.doubled (I : Letter e σ S X 2)
    (rf : ∀ n, Regular (normalised σ 1 f n)) (hm : MaximalBoxes ν (normalised σ 1 f))
    (hf : Velocity e S X f x)
    (h : ReturnWindow e S X 2 1 x p d) (k : ReturnWindow e S X 2 1 y q b) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (withShifts ν σ I.spatial I.strong (sample σ f) ((regular_base (rf 0)).sample σ)
        (fun _ => y) (fun _ => k.velocity.all)) := by
  rw [I.window_identity law rf hf h.velocity.all k]
  have h₁ := hm.with_square t law I.spatial I.strong rf k.raise_bound
  have h₂ := (hm.with_square t law I.spatial I.strong rf k.lower_bound).derivative law (squareCosts μ) X
  have h₃ := k.stationary_product (ν := ν) I t law h
  exact (h₁.mono zero_le_one).add (squareCosts μ) ((h₂.mono zero_le_one).sub (squareCosts μ) h₃)

end QINilpotent.PaperI.Areas
