module

public import QINilpotent.PaperI.WordComparison.Theorem

/-! The ordinary first and second projections agree with the intrinsic sections on brackets. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

open LieSubmodule

theorem ordinary_layers (X : Split Q) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (R₂ : Piece (second I) (third I) W),
      (∀ x ∈ I, (X.project 0).comp V.s (V.p x) = X.project 0 x) ∧
      ∀ x y, (X.project 1).comp R₂.s (beta V R₂ x y) =
        X.twoBracket ((X.project 0).comp V.s x) ((X.project 0).comp V.s y) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂
  have kill : (second I).toSubmodule ≤ LinearMap.ker (X.project 0) := by
    rw [second,lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,_,y,_,rfl⟩
    exact X.ordinary.kill _ _
  have skip : (third I).toSubmodule ≤ LinearMap.ker (X.project 1) := by
    rw [third,lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,_,y,hy,rfl⟩
    change X.project 1 (d.ad x y) = 0
    rw [X.twoBracket_project,LinearMap.mem_ker.mp (kill hy),map_zero]
  refine ⟨V.descend _ (fun _ hx => kill hx),fun x y => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,beta_apply,
    R₂.descend (X.project 1) (fun _ hx => skip hx) _ (lie_mem_lie (V.mem x) (V.mem y))]
  exact X.twoBracket_project _ _

end QINilpotent.PaperI.Geometry
