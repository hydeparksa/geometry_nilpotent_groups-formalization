module

public import QINilpotent.PaperI.LiftGraph.Orthogonal

/-! The lifted primitive and the projection of its full covariant derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (V : Piece N (second N) U) {M : Space S} {p : Values U (Hilbert μ)}
    {A : L →ₗ[ℝ] H} {v : L →ₗ[ℝ] Values H (Hilbert μ)}

noncomputable def raw (A : L →ₗ[ℝ] H) (M : Space S) (p : Values U (Hilbert μ))
    (v : L →ₗ[ℝ] Values H (Hilbert μ)) : L →ₗ[ℝ] Values H (Hilbert μ) where
  toFun x := push V.s (cut M (push V.p (v x)) - push (V.act A x) p)
  map_add' x y := by
    apply LinearMap.ext
    intro f
    simp [push_apply,LinearMap.comp_add,cut_apply]
    abel
  map_smul' t x := by
    apply LinearMap.ext
    intro f
    simp [push_apply,LinearMap.comp_smul,cut_apply,smul_sub]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem raw_apply (x : L) : raw V A M p v x =
    push V.s (cut M (push V.p (v x)) - push (V.act A x) p) := rfl

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lift_section (p : Values U (Hilbert μ)) : push V.p (push V.s p) = p := by
  apply LinearMap.ext
  intro f
  rw [push_apply,push_apply]
  exact congrArg p (LinearMap.ext fun u => congrArg f (V.inv u))

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lift_action (x : L) :
    push V.p (push (bracket H (A x)) (push V.s p)) = push (V.act A x) p := rfl

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lift_first (x : L) :
    push V.p (cov A (push V.s p) (raw V A M p v) x) = cut M (push V.p (v x)) := by
  rw [cov_apply,raw_apply,map_add,lift_section,lift_action,sub_add_cancel]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lift_cut (hp : cut M p = p) (x : L) :
    cut M (cov A (push V.s p) (raw V A M p v) x) = cov A (push V.s p) (raw V A M p v) x := by
  simp only [cov_apply,raw_apply,map_add,map_sub,cut_push,cut_cut,hp]

end QINilpotent.PaperI.Mark
