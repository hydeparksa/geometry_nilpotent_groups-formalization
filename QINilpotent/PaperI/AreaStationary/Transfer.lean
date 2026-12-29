module

public import QINilpotent.PaperI.AreaHigh.Algebra
public import QINilpotent.PaperI.AreaLetter.Replacement
public import QINilpotent.PaperI.ListInside.Shifted

/-! A strict weak error relative to a stationary field gives square estimates on mass-zero tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}
    [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    [IsInvInvariant ν] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include t law hν

theorem stationary_tested (I : Letter e σ S X a) (hc : ∀ n, Continuous (F n))
    (h : ∃ H : Hilbert μ, PolyMoments μ H ∧ LineCost e X u
      (fun n g => F n g - shifted σ S H n g)) (hu : u < 0) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1 (paired ν F hc) := by
  obtain ⟨H,hH,b⟩ := h
  have hh := b.strict ν law (fun n => (hc n).sub (shifted_cont σ I.strong H n)) hu
    (ν.map e.exp.symm)
  have he (v : Family e μ) : atHeight 0 v = v := by
    funext n
    simp [atHeight]
  rw [he,paired_sub hc (shifted_cont σ I.strong H)] at hh
  have hj := (hh.mono zero_le_one).add (squareCosts μ)
    (t.tested_single I.strong I.spatial law hν hH)
  rwa [sub_add_cancel] at hj

theorem Letter.replacement_tested [LocallyCompactSpace G] (I : Letter e σ S X a)
    (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (hf : Velocity e S X f x) (cf : Continuous f) (b : BoxCost u (sample σ f))
    (fx : I.flow.Fresh r x) (fy : I.flow.Fresh v y) (hi : u+a*v ≤ d)
    (he : a*w ≤ d) (hw : 0 < w) (hl : w < 1) (hp : r+v ≤ w) (hd : d < a) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (paired ν (fun n g => product (sample σ f n g) (shifted σ S y n g))
        (fun n => ((b.regular (sample_cont σ cf) n).product
          (shifted_regular σ I.spatial I.strong hy.all n)).continuous)) :=
  stationary_tested t law hν I _ (I.replacement hx hy hf b fx fy hi he hw hl hp) (sub_neg.mpr hd)

end QINilpotent.PaperI.Areas
