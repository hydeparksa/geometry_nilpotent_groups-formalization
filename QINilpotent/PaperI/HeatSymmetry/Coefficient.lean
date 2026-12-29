module

public import QINilpotent.PaperI.HeatSymmetry.Adjoint

/-! A compactly supported germ of a matrix coefficient intertwines all derived words. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap ContDiff
open FreeAlgebra (lift lift_ι_apply)
open Operator Heat

namespace Unitary
attribute [local instance] InnerProductSpace.complexToReal

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [IsTopologicalGroup G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Unitary G E) (law : smoothLaw e) (l : E →L[ℝ] ℝ)

omit [IsTopologicalGroup G] in
theorem coefficient (x : π.vectors e) :
    ∃ φ : Kernel e, φ.val =ᶠ[𝓝 1] fun y => l (π.act y x.val) := by
  let f := fun y => l (π.act y x.val)
  have s : smooth e f := l.contDiff.comp (π.orbit_smooth x)
  refine ⟨⟨fun y => (core e).val y * f y,
    ContDiff.mul (test_smooth (core e)) s,(test_compact (core e)).mul_right,subset_univ _⟩,?_⟩
  have t : Tendsto e.exp.symm (𝓝 1) (𝓝 0) := by
    simpa only [← e.zero,e.exp.symm_apply_apply] using e.exp.symm.continuous.tendsto 1
  filter_upwards [t.eventually cutoff_eventual] with y h
  have a : (core e).val y = 1 := by
    have := (core_apply e (e.exp.symm y)).trans h
    simpa only [value,e.exp.apply_symm_apply] using this
  exact (congrArg (· * f y) a).trans (one_mul _)

omit [FiniteDimensional ℝ L] in
theorem coefficient_word (X : ι → L) (P : Operator ι) (x : π.vectors e)
    (φ : Kernel e) (h : φ.val =ᶠ[𝓝 1] fun y => l (π.act y x.val)) :
    (onK law X P φ).val =ᶠ[𝓝 1] fun y =>
      l (π.act y (lift ℝ (fun j => π.derived law (X j)) P x).val) := by
  induction P using FreeAlgebra.induction generalizing x φ with
  | grade0 t =>
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,LinearMap.smul_apply]
    filter_upwards [h] with y hy
    change t • φ.val y = l (π.realAction y (t • x.val))
    rw [map_smul,map_smul,hy]
    rfl
  | grade1 i =>
    rw [onK_letter,lift_ι_apply]
    filter_upwards [h.eventuallyEq_nhds] with y hy
    have t : Tendsto (fun r : ℝ => y * e.exp (r • X i)) (𝓝 0) (𝓝 y) := by
      simpa only [zero_smul,e.zero,mul_one] using
        (show Continuous (fun r : ℝ => y * e.exp (r • X i)) by fun_prop).tendsto 0
    have k := l.hasFDerivAt.comp_hasDerivAt 0 (field_zero law (π.orbit_smooth x) y (X i))
    have r := (field_zero law (test_smooth φ) y (X i)).unique
      (k.congr_of_eventuallyEq (hy.comp_tendsto t))
    exact r.trans (congrArg l (π.orbit_derivative law (X i) x y).symm)
  | mul P Q ih jh =>
    rw [map_mul,map_mul]
    exact ih _ _ (jh _ _ h)
  | add P Q ih jh =>
    rw [map_add,map_add]
    filter_upwards [ih _ _ h,jh _ _ h] with y a b
    simp only [LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,map_add,a,b]

end Unitary

end QINilpotent.PaperI.Estimates
