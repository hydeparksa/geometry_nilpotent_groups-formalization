module

public import QINilpotent.PaperI.AreaWeak.Weight

/-! Restricting a continuous field to left-invariant lines in the free list. -/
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

noncomputable def along (e : ExpChart G L) (X : L) (f : G → Hilbert μ) (g : G) (t : ℝ) :=
  f (g * e.exp (t • X))

noncomputable def sweep (e : ExpChart G L) (X : L) (f : G → Hilbert μ) (g : G) :=
  total (along e X f g) 1

theorem along_cont (e : ExpChart G L) (X : L) (hf : Continuous f) :
    Continuous (Function.uncurry (along e X f)) :=
  hf.comp (continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const)))

theorem line_cont (e : ExpChart G L) (X : L) (hf : Continuous f) (g : G) :
    Continuous (along e X f g) :=
  hf.comp (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))

theorem total_along (e : ExpChart G L) (X : L) (hf : Continuous f) :
    Continuous (fun p : G × ℝ => total (along e X f p.1) p.2) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : G × ℝ => along e X f p.1) ?_ continuous_snd
  exact (along_cont e X hf).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem sweep_cont (e : ExpChart G L) (X : L) (hf : Continuous f) :
    Continuous (sweep e X f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (along_cont e X hf) _ _

theorem major_cont (e : ExpChart G L) (X : L) (hf : Continuous f) (C : ℝ) :
    Continuous (fun g => major C (along e X f g)) :=
  (abs_cont (sweep_cont e X hf)).add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun g t => |total (along e X f g) t|) (abs_cont (total_along e X hf)) _ _).const_smul C)

omit [IsTopologicalGroup G] in
theorem test_bound {b : ℕ} (h : SmallTest b C φ) (g : G) : |φ.val g| ≤ C := by
  simpa only [value,e.exp.apply_symm_apply,Real.norm_eq_abs] using h.bound (e.exp.symm g)

theorem sweep_le (law : smoothLaw e) (hf : Continuous f) (g : G)
    (h : SmallTest 1 1 φ) (hd : SmallTest 0 C (testField law univ X φ)) :
    |sweep e X (fun x => φ.val x • f x) g| ≤ major C (along e X f g) := by
  refine weighted_le (line_cont e X hf g) (w := fun t => φ.val (g * e.exp (t • X)))
    (h := fun t => (testField law univ X φ).val (g * e.exp (t • X)))
    (field_line law (test_smooth φ) g X) ?_ (test_bound h _) (fun _ => test_bound hd _)
  exact (test_cont _).comp
    (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const)))

end QINilpotent.PaperI.Areas
