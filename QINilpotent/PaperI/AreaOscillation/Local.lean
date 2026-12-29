module

public import QINilpotent.PaperI.AreaLetter.Derivative

/-! Local cancellation against the incoming value on a line. -/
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
variable {b : G → ℝ → Hilbert μ}

noncomputable def oscillation (e : ExpChart G L) (X : L) (f : G → Hilbert μ)
    (g : G) (t : ℝ) := along e X f g t - f g

noncomputable def boundaryTest (law : smoothLaw e) (X : L) (φ : Kernel e)
    (b : G → ℝ → Hilbert μ) (g : G) :=
  φ.val (g * e.exp ((1:ℝ) • X)) • b g 1 -
    ∫ t in (0:ℝ)..1, (testField law univ X φ).val (g * e.exp (t • X)) • b g t

theorem oscillation_cont (e : ExpChart G L) (X : L) (hf : Continuous f) :
    Continuous (Function.uncurry (oscillation e X f)) :=
  (along_cont e X hf).sub (hf.comp continuous_fst)

theorem boundary_cont (law : smoothLaw e) (X : L) (φ : Kernel e)
    (hb : Continuous (Function.uncurry b)) : Continuous (boundaryTest law X φ b) := by
  have hh : Continuous (fun g : G => b g 1) :=
    hb.comp (continuous_id.prodMk continuous_const)
  have he : Continuous (fun g => φ.val (g * e.exp ((1:ℝ) • X))) :=
    (test_cont φ).comp (continuous_id.mul continuous_const)
  refine (he.smul hh).sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun g t => (testField law univ X φ).val (g * e.exp (t • X)) • b g t) ?_ _ _)
  exact ((test_cont _).comp
    (continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const)))).smul hb

theorem boundary_formula (law : smoothLaw e) (X : L) (φ : Kernel e) (hf : Continuous f) (g : G) :
    boundaryTest law X φ (oscillation e X f) g =
      along e X (fun x => φ.val x • f x) g 1 - along e X (fun x => φ.val x • f x) g 0 -
      sweep e X (fun x => (testField law univ X φ).val x • f x) g := by
  let ψ := testField law univ X φ
  have hc : Continuous (fun t : ℝ => ψ.val (g * e.exp (t • X))) :=
    (test_cont ψ).comp
      (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => field_line law (test_smooth φ) g X t) (hc.intervalIntegrable _ _)
  have hm : IntervalIntegrable (fun t => ψ.val (g * e.exp (t • X)) • f (g * e.exp (t • X)))
      volume 0 1 := (hc.smul (line_cont e X hf g)).intervalIntegrable _ _
  have hn : IntervalIntegrable (fun t => ψ.val (g * e.exp (t • X)) • f g)
      volume 0 1 := (hc.smul (continuous_const (y := f g))).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..1, ψ.val (g * e.exp (t • X))) = _ at hi
  simp only [boundaryTest,oscillation,smul_sub,sweep,total,along]
  erw [intervalIntegral.integral_sub hm hn]
  erw [intervalIntegral.integral_smul_const,hi,sub_smul]
  simp only [zero_smul,e.zero,mul_one,ψ]
  abel

end QINilpotent.PaperI.Areas
