module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Weights

/-! The loss criterion in the contragredient representation, with graded restriction. -/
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
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
namespace Inverse

theorem HasWeight.loss (t : HasWeight K n q θ) (p : PolarGroup (fullGroup H.horizontal))
    (a : Irreducible H) (h : Highest K μ ρ) : q • μ - θ ∈ K.cone := by
  rw [← K.opposite_cone p]
  exact ((weight_iff p).mp t).loss p (irreducible_iff.mp a).absolute (highest_iff.mp h)

theorem HasWeight.coordinates (t : HasWeight K n q θ) (p : PolarGroup (fullGroup H.horizontal))
    (a : Irreducible H) (h : Highest K μ ρ) :
    ∃ b : K.Node → ℕ, (∑ i, b i • i.val) = q • μ - θ :=
  ChamberC.cone_iff.mp (t.loss p a h)

theorem HasWeight.unique_coordinates (t : HasWeight K n q θ)
    (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (a : Irreducible H) (h : Highest K μ ρ) :
    ∃! c : K.Node → ℕ, (∑ i, c i • i.val) = q • μ - θ := by
  obtain ⟨r,v⟩ := t.coordinates p a h
  exact ⟨r,v,fun _ n => ChamberC.combine_injective p her (n.trans v.symm)⟩

theorem sym_loss_graded [IsIsometricSMul G G] (tr : TransposeStable H)
    (a : Irreducible H) (h : Highest K μ ρ) (stable : Stable S) (mv : Moves S)
    (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      (InjOn (restriction H ρ n q) (highestSpace K S θ) ∧ NoHigher K μ n q (q • μ - θ)) ∨
        InjOn (product H ρ n q) (highestSpace K S θ)) : globalAffinity D := by
  refine Cohom.sym_loss tr (irreducible_iff.mp a) (highest_iff.mp h) (stable_iff.mp stable)
    (moves_iff.mp mv) ?_
  intro θ
  rw [← highestSpace_eq tr.polar,← noHigher_iff tr.polar]
  exact test θ

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
