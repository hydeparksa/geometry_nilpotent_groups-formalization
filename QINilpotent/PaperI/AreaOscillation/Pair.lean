module

public import QINilpotent.PaperI.AreaOscillation.Major

/-! Haar averaging removes the incoming constant without differentiating the increment. -/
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

theorem boundary_pair (law : smoothLaw e) (hf : Continuous f) (X : L)
    (hk : IsCompact K) (hs : Supported K φ) :
    (∫ g in strip e X K, boundaryTest law X φ (oscillation e X f) g ∂ν) =
      -pair ν f hf (testField law univ X φ) := by
  have hb := strip_compact e X hk
  have hi (t : ℝ) : IntegrableOn
      (fun g => along e X (fun x => φ.val x • f x) g t) (strip e X K) ν :=
    ((along_cont e X ((test_cont φ).smul hf)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hb
  have hj := (sweep_cont e X ((test_cont (testField law univ X φ)).smul hf)).continuousOn
    (s := strip e X K)
  erw [funext (boundary_formula law X φ hf),
    integral_sub ((hi 1).sub (hi 0)) (hj.integrableOn_compact hb),
    integral_sub (hi 1) (hi 0),translated_pair ν X hf hs (right_mem_Icc.mpr zero_le_one),
    translated_pair ν X hf hs (left_mem_Icc.mpr zero_le_one),sub_self,zero_sub,
    sweep_pair ν X hf hk (hs.field law X)]

theorem oscillation_major (law : smoothLaw e) (hf : Continuous f) (hK : IsCompact K)
    (hs : Supported K φ) (h : SmallTest 1 1 φ) (hd : SmallTest 0 C (testField law univ X φ)) :
    |-pair ν f hf (testField law univ X φ)| ≤
      ∫ g in strip e X K, boundaryMajor C (oscillation e X f) g ∂ν := by
  rw [← boundary_pair ν law hf X hK hs]
  have hk := strip_compact e X hK
  have hc := oscillation_cont e X hf
  exact abs_integral ((boundary_cont law X φ hc).continuousOn.integrableOn_compact hk)
    ((boundaryMajor_cont C hc).continuousOn.integrableOn_compact hk)
    (fun g => boundary_le law g ((line_cont e X hf g).sub continuous_const) h hd)

end QINilpotent.PaperI.Areas
