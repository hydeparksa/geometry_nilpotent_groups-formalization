module

public import QINilpotent.PaperII.SymbolCohomologyLong.Restriction

/-! The ideal quotient in §21, including the same identification in every positive exterior degree. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {η : Dual ℂ (Vec V)} {m r : ℕ}

variable (s : ρ u = 1)


noncomputable def idealEquiv (H : Stratified e D i c) (s : ρ u = 1) (n q : ℕ) :
    (Classes H ρ n q ⧸ (N H s n q).range) ≃ₗ[ℂ] (restriction H ρ (n+1) (q+1)).ker :=
  ((Submodule.quotEquivOfEq _ _ (range_N s H n q)).trans
    (wedgeBy H ρ n q).quotKerEquivRange).trans (LinearEquiv.ofEq _ _ (range_wedge s H n q))

theorem idealEquiv_apply (v : Classes H ρ n q) :
    (idealEquiv H s n q (Submodule.Quotient.mk v)).val = wedgeBy H ρ n q v := by
  rw [idealEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  exact (wedgeBy H ρ n q).quotKerEquivRange_apply_mk v

/-- The quotient of first cohomology used for defining relations. -/
noncomputable abbrev firstEquiv (H : Stratified e D i c) (s : ρ u = 1) (j : ℕ) :
    (Classes H ρ 0 j ⧸ (N H s 0 j).range) ≃ₗ[ℂ] (restriction H ρ 1 (j+1)).ker :=
  idealEquiv H s 0 j

end SymbolComplex.Cohom

end QINilpotent.PaperII
