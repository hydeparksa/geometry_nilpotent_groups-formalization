module

public import QINilpotent.PaperI.AreaWeak.Boxes

/-! A physical density of integrated cost k on an arm of length rᵃ has weak cost k−a. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {f : G → Hilbert μ} {φ : Kernel e} {C : ℝ} {K : Set L}

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]

theorem line_major (law : smoothLaw e) (hf : Continuous f) (hK : IsCompact K)
    (hs : Supported K φ) (h : SmallTest 1 1 φ) (hd : SmallTest 0 C (testField law univ X φ)) :
    |pair ν f hf φ| ≤ ∫ g in strip e X K, major C (along e X f g) ∂ν := by
  rw [← sweep_pair ν X hf hK hs]
  have hk := strip_compact e X hK
  exact abs_integral ((sweep_cont e X ((test_cont φ).smul hf)).continuousOn.integrableOn_compact hk)
    ((major_cont e X hf C).continuousOn.integrableOn_compact hk)
    (fun g => sweep_le law hf g h hd)

variable [IsProbabilityMeasure μ] {u d : ℝ} {w : ℕ → G → Hilbert μ}

theorem LineCost.weak (h : LineCost e X u w) (law : smoothLaw e)
    (hw : ∀ n, Continuous (w n)) : WeakCost u (paired (e := e) ν w hw) := by
  intro K hK
  have hk := strip_compact e X hK
  obtain ⟨J,hJ,hb⟩ := h _ hk
  obtain ⟨D,hD,hd⟩ := field_size law hK 0 X
  refine ⟨1,_,fun n => ∫ g in strip e X K, major D (along e X (w n) g) ∂ν,
    hJ.scale (show 0 ≤ ν.real (strip e X K)*(1+D) by positivity),fun n => ?_,
    fun _ hs ha n => line_major ν law (hw n) hK hs ha (by simpa using hd hs ha)⟩
  have hh (g : G) (hg : g ∈ strip e X K) :=
    major_bound (line_cont e X (hw n) g) hD.le
      (fun t ht => hb n (g,t) ⟨hg,ht⟩)
  refine (Bound.setIntegral hk.measurableSet hk.measure_lt_top.ne
    ((major_cont e X (hw n) D).continuousOn.integrableOn_compact hk) ?_ hh).mono
      (fun _ => le_of_eq (by ring))
  exact fun p => mul_nonneg (by positivity) (mul_nonneg (hJ.nonneg p) (by positivity))

theorem LineCost.strict (h : LineCost e X u w) (law : smoothLaw e)
    (hw : ∀ n, Continuous (w n)) (hd : u < d) [MeasurableSpace L] (ρ : Measure L) :
    Tested (Square μ) ρ 0 (atHeight d (paired (e := e) ν w hw)) :=
  (h.weak ν law hw).strict ρ hd

end QINilpotent.PaperI.Areas
