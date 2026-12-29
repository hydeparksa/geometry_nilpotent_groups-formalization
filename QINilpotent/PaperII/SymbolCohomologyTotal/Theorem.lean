module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Theorem
public import QINilpotent.PaperII.SymbolCohomologyTotal.Cup

/-! The loss test for inverse pullback, using the full cohomology of the ideal. -/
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

theorem Moves.nontrivial (a : Moves S) : S ≠ ⊥ := by
  obtain ⟨X,t,z,m,r⟩ := a
  intro b
  rw [b,Submodule.mem_bot] at m
  exact r (by rw [m,map_zero])

variable [IsIsometricSMul G G]

/-- Restriction and the loss condition may be replaced by multiplication on any
of the highest-vector spaces. The exterior degree is `n+1`. -/
theorem sym_loss (tr : TransposeStable H) (a : Irreducible H) (h : Highest K μ ρ)
    (stable : Stable S) (mv : Moves S)
    (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      (InjOn (Total.toIdeal H ρ n q) (highestSpace K S θ) ∧ NoHigher K μ n q (q • μ - θ)) ∨
        InjOn (Total.multiply H ρ n q) (highestSpace K S θ)) : globalAffinity D := by
  refine sym_loss_graded tr a h stable mv ?_
  simpa only [Total.toIdeal_injOn,Total.multiply_injOn] using test

theorem sym_restriction (tr : TransposeStable H) (a : Irreducible H) (h : Highest K μ ρ)
    (stable : Stable S) (mv : Moves S) (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      InjOn (Total.toIdeal H ρ n q) (highestSpace K S θ) ∧ NoHigher K μ n q (q • μ - θ)) :
    globalAffinity D :=
  sym_loss tr a h stable mv (fun θ v => Or.inl (test θ v))

theorem sym_cup (tr : TransposeStable H) (a : Irreducible H) (h : Highest K μ ρ)
    (stable : Stable S) (mv : Moves S) (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      InjOn (Total.multiply H ρ n q) (highestSpace K S θ)) : globalAffinity D :=
  sym_loss tr a h stable mv (fun θ v => Or.inr (test θ v))

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
