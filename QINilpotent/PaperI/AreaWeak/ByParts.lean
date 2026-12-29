module

public import QINilpotent.PaperI.AreaWeak.Haar

/-! Transposition of a continuous directional derivative against any compact test. -/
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

variable {h : G → Hilbert μ}

omit [IsTopologicalGroup G] in
theorem line_derivative
    (hd : ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • X))) (h g) 0) (g : G) (t : ℝ) :
    HasDerivAt (along e X f g) (along e X h g t) t := by
  have hh := hd (g * e.exp (t • X))
  rw [← sub_self t] at hh
  simpa only [along,mul_assoc,← e.line,add_sub_cancel] using! hh.comp_sub_const t t

theorem sweep_parts (law : smoothLaw e) (hh : Continuous h) (X : L)
    (hd : ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • X))) (h g) 0)
    (φ : Kernel e) (g : G) :
    sweep e X (fun x => φ.val x • h x) g =
      along e X (fun x => φ.val x • f x) g 1 - along e X (fun x => φ.val x • f x) g 0 -
      sweep e X (fun x => (testField law univ X φ).val x • f x) g := by
  have hc : Continuous (fun t : ℝ => (testField law univ X φ).val (g * e.exp (t • X))) :=
    (test_cont _).comp
      (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))
  exact intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun t _ => field_line law (test_smooth φ) g X t) (fun t _ => line_derivative hd g t)
    (hc.intervalIntegrable _ _) ((line_cont e X hh g).intervalIntegrable _ _)

variable [MeasurableSpace G] [BorelSpace G]

theorem by_parts (law : smoothLaw e) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] [ν.IsMulRightInvariant] (hf : Continuous f) (hh : Continuous h) (X : L)
    (hd : ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • X))) (h g) 0) (φ : Kernel e) :
    pair ν h hh φ = -pair ν f hf (testField law univ X φ) := by
  have hs : Supported (tsupport (value φ)) φ := Subset.rfl
  have hk := (value_compact φ).isCompact
  have hb := strip_compact e X hk
  have hi (t : ℝ) : IntegrableOn
      (fun g => along e X (fun x => φ.val x • f x) g t) (strip e X (tsupport (value φ))) ν :=
    ((along_cont e X ((test_cont φ).smul hf)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hb
  have hj := (sweep_cont e X ((test_cont (testField law univ X φ)).smul hf)).continuousOn
    (s := strip e X (tsupport (value φ)))
  erw [← sweep_pair ν X hh hk hs,funext (sweep_parts law hh X hd φ),
    integral_sub ((hi 1).sub (hi 0)) (hj.integrableOn_compact hb),
    integral_sub (hi 1) (hi 0),translated_pair ν X hf hs (right_mem_Icc.mpr zero_le_one),
    translated_pair ν X hf hs (left_mem_Icc.mpr zero_le_one),sub_self,zero_sub,
    sweep_pair ν X hf hk (hs.field law X)]

end QINilpotent.PaperI.Areas
