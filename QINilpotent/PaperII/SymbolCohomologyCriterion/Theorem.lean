module

public import QINilpotent.PaperII.SymbolCohomologyAction.Weights
public import QINilpotent.PaperII.SymbolComplexOrder.Theorem

/-! Paper II, §20. The restriction criterion and the cup alternative on the highest-vector spaces. -/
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

variable [IsIsometricSMul G G]

/-- On each nonzero highest-vector space choose either injective restriction with no
higher loss of at most the given size, or injective multiplication. -/
theorem sym_loss (tr : TransposeStable H) (a : AbsoluteDual H) (h : K.Highest μ ρ)
    (stable : Stable S) (mv : Moves S)
    (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      (InjOn (restriction H ρ n q) (highestSpace K S θ) ∧ NoHigher K μ n q (q • μ - θ)) ∨
        InjOn (product H ρ n q) (highestSpace K S θ)) : globalAffinity D := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology tr.polar n q
  obtain ⟨P⟩ := projection tr.polar (kernel_stable H n)
  refine sym_loss_roots tr a h (stable.rows_stable R P) (mv.moves_rows R P) ?_
  intro θ l t b
  obtain ⟨v,d⟩ := (realised_high R P).mpr ⟨t,b⟩
  have z : highestSpace K S θ ≠ ⊥ := fun e => d ((Submodule.mem_bot ℂ).mp (e ▸ v))
  rcases test θ z with ⟨u,i⟩|u
  · exact Or.inl ⟨(noHigher_iff tr.polar).mp i,(restriction_iff R P ρ l).mp
      (fun r => d (u v (Submodule.zero_mem _) (r.trans (map_zero _).symm)))⟩
  exact Or.inr ((product_iff R P ρ l).mp
    (fun r => d (u v (Submodule.zero_mem _) (r.trans (map_zero _).symm))))

theorem sym_restriction (tr : TransposeStable H) (a : AbsoluteDual H) (h : K.Highest μ ρ)
    (stable : Stable S) (mv : Moves S) (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      InjOn (restriction H ρ n q) (highestSpace K S θ) ∧ NoHigher K μ n q (q • μ - θ)) :
    globalAffinity D :=
  sym_loss tr a h stable mv (fun θ v => Or.inl (test θ v))

theorem sym_cup (tr : TransposeStable H) (a : AbsoluteDual H) (h : K.Highest μ ρ)
    (stable : Stable S) (mv : Moves S) (test : ∀ θ, highestSpace K S θ ≠ ⊥ →
      InjOn (product H ρ n q) (highestSpace K S θ)) : globalAffinity D :=
  sym_loss tr a h stable mv (fun θ v => Or.inr (test θ v))

end SymbolComplex.Cohom

end QINilpotent.PaperII
