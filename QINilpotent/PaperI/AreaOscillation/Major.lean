module

public import QINilpotent.PaperI.AreaOscillation.Local

/-! Uniform control of the boundary and the integral by oscillations on the unit line. -/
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

noncomputable def boundaryMajor (C : ℝ) (b : G → ℝ → Hilbert μ) (g : G) :=
  |b g 1| + C • ∫ t in (0:ℝ)..1, |b g t|

omit [Group G] [IsTopologicalGroup G] in
theorem boundaryMajor_cont (C : ℝ) (hb : Continuous (Function.uncurry b)) :
    Continuous (boundaryMajor C b) := by
  have hc : Continuous (fun g : G => b g 1) :=
    hb.comp (continuous_id.prodMk continuous_const)
  exact (abs_cont hc).add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun g t => |b g t|) (abs_cont hb) _ _).const_smul C)

theorem boundary_le (law : smoothLaw e) (g : G) (hb : Continuous (b g))
    (h : SmallTest 1 1 φ) (hd : SmallTest 0 C (testField law univ X φ)) :
    |boundaryTest law X φ b g| ≤ boundaryMajor C b g := by
  have hc : Continuous (fun t : ℝ => (testField law univ X φ).val (g * e.exp (t • X))) :=
    (test_cont _).comp
      (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))
  rw [boundaryMajor,boundaryTest,sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_smul_eq]
    exact (smul_le_smul_of_nonneg_right (test_bound h _) (abs_nonneg _)).trans_eq (one_smul _ _)
  · rw [abs_neg,← intervalIntegral.integral_smul,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine abs_integral ((hc.smul hb).intervalIntegrable _ _).1
      (((abs_cont hb).const_smul C).intervalIntegrable _ _).1 fun t => ?_
    rw [abs_smul_eq]
    exact smul_le_smul_of_nonneg_right (test_bound hd _) (abs_nonneg _)

omit [Group G] [IsTopologicalGroup G] [MetricSpace G] in
theorem boundary_bound [IsProbabilityMeasure μ] {J : ℝ≥0∞ → ℝ} (g : G) (hc : 0 ≤ C)
    (hb : Continuous (b g)) (h : ∀ t ∈ Icc (0:ℝ) 1, Bound J (b g t)) :
    Bound (fun p => (1+C)*J p) (boundaryMajor C b g) := by
  have hi := Bound.segment zero_le_one ((abs_cont hb).intervalIntegrable _ _)
    (fun t ht => (h _ ht).abs)
  exact ((h 1 ⟨zero_le_one,le_rfl⟩).abs.add (hi.scale hc)).mono fun _ => le_of_eq (by ring)

end QINilpotent.PaperI.Areas
