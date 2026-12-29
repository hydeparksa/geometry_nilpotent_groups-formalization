module

public import QINilpotent.Common.ProductError
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! A logarithmic centre of mass in a nilpotent group. Start at the
identity, average the current error and add it in exponential
coordinates. Two initial guesses agree through level n after n steps.
Only the final interpretation of the fixed point uses mass one. -/
@[expose] public section
namespace QINilpotent.CentralFiltration
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L] {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    {χ : Y → ℝ} {f : Y → L}

noncomputable def improve (e : ExpChart G L) (μ : Measure Y) (χ : Y → ℝ) (f : Y → L) (x : L) :=
  ∫ y, χ y • (x + e.product (-x,f y)) ∂μ

noncomputable def logMean (e : ExpChart G L) (μ : Measure Y) (χ : Y → ℝ) (f : Y → L)
    (n : ℕ) := (improve e μ χ f)^[n] 0

omit [TopologicalSpace Y] [IsFiniteMeasureOnCompacts μ] [BorelSpace Y] in
theorem integral_mem {N : Submodule ℝ L} (hi : Integrable f μ) (hf : ∀ y, f y ∈ N) :
    (∫ y, f y ∂μ) ∈ N := by
  have : IsClosed (N : Set L) := N.isClosed_of_finiteDimensional
  have hz (y : Y) : N.mkQL (f y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hf y)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change N.mkQL (∫ y, f y ∂μ) = 0
  rw [← N.mkQL.integral_comp_comm hi]
  simp only [hz,integral_zero]

variable (hχ : Continuous χ) (hs : HasCompactSupport χ) (hf : Continuous f)
include hχ hs hf

theorem improve_eq (e : ExpChart G L) (mass : (∫ y, χ y ∂μ) = 1) (x : L) :
    improve e μ χ f x = x + ∫ y, χ y • e.product (-x,f y) ∂μ := by
  have cont : Continuous (fun y => e.product (-x,f y)) :=
    e.exp.symm.continuous.comp ((continuous_const (y := e.exp (-x))).mul (e.exp.continuous.comp hf))
  have a : Integrable (fun y => χ y • x) μ :=
    (hχ.smul continuous_const).integrable_of_hasCompactSupport hs.smul_right
  have b : Integrable (fun y => χ y • e.product (-x,f y)) μ :=
    (hχ.smul cont).integrable_of_hasCompactSupport hs.smul_right
  simp only [improve,smul_add,integral_add a b,integral_smul_const,mass,one_smul]

theorem improve_mem {x z : L} {j : ℕ} (h : x-z ∈ C.stage j) :
    improve e μ χ f x - improve e μ χ f z ∈ C.stage (j+1) := by
  have hi (a : L) : Integrable (fun y => χ y • (a + e.product (-a,f y))) μ :=
    (hχ.smul (continuous_const.add (C.smooth.continuous.comp
      (continuous_const.prodMk hf)))).integrable_of_hasCompactSupport hs.smul_right
  unfold improve
  rw [← integral_sub (hi x) (hi z)]
  refine integral_mem μ ((hi x).sub (hi z)) (fun y => ?_)
  rw [← smul_sub]
  apply Submodule.smul_mem
  have h' : -x - -z ∈ C.stage j := by simpa only [neg_sub_neg,neg_sub] using (C.stage j).neg_mem h
  convert C.product_error h' (show f y - f y ∈ C.stage j by simp) using 1
  abel

include C in
theorem improve_unique (x z : L) :
    (improve e μ χ f)^[c] x = (improve e μ χ f)^[c] z := by
  have all (j : ℕ) : (improve e μ χ f)^[j] x - (improve e μ χ f)^[j] z ∈ C.stage j := by
    induction j with
    | zero => simp [C.start]
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact C.improve_mem μ hχ hs hf ih
  simpa only [C.stop,Submodule.mem_bot,sub_eq_zero] using all c

include C in
theorem logMean_iff (mass : (∫ y, χ y ∂μ) = 1) (x : L) :
    logMean e μ χ f c = x ↔ (∫ y, χ y • e.product (-x,f y) ∂μ) = 0 := by
  have eq : improve e μ χ f x = x ↔ (∫ y, χ y • e.product (-x,f y) ∂μ) = 0 := by
    rw [improve_eq μ hχ hs hf e mass,add_eq_left]
  rw [← eq]
  constructor
  · rintro rfl
    unfold logMean
    rw [← Function.iterate_succ_apply' (improve e μ χ f),Function.iterate_succ_apply]
    exact C.improve_unique μ hχ hs hf _ _
  · intro hx
    exact (C.improve_unique μ hχ hs hf 0 x).trans (Function.iterate_fixed hx c)

end QINilpotent.CentralFiltration
