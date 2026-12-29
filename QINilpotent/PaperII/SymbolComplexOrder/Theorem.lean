module

public import QINilpotent.PaperII.SymbolComplexOrder.Homology
public import QINilpotent.PaperII.SymbolComplexRigidity.Theorem

/-! Paper II, Theorem sym:loss in the positive-root order. With inverse pullback the positive system is the opposite of that on chains. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}

def AbsoluteDual (H : Stratified e D i c) :=
  ∀ S : Submodule ℂ (Dual ℂ (Vec V)),
    (∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ l ∈ S, l.comp (dv H X) ∈ S) →
      S = ⊥ ∨ S = ⊤

theorem AbsoluteDual.absolute (a : AbsoluteDual H) : Absolute H := by
  intro S h
  have t := a S.dualAnnihilator (fun X x l m => (Submodule.mem_dualAnnihilator _).mpr
    (fun y z => (Submodule.mem_dualAnnihilator _).mp m _ (h X x y z)))
  rcases t with p|p
  · exact Or.inr (Submodule.dualAnnihilator_eq_bot_iff.mp p)
  left
  apply eq_bot_iff.mpr
  intro x e
  rw [Submodule.mem_bot]
  by_contra v
  obtain ⟨l,u⟩ := Module.Projective.exists_dual_ne_zero ℂ v
  have m : l ∈ S.dualAnnihilator := by rw [p]; exact Submodule.mem_top
  exact u ((Submodule.mem_dualAnnihilator _).mp m _ e)

variable [IsIsometricSMul G G]

theorem sym_loss_roots (tr : TransposeStable H) (a : AbsoluteDual H) (h : K.Highest μ ρ)
    (stable : R.Stable S) (mv : MovesC R S)
    (test : ∀ ⦃θ l⦄, row l ∈ S → K.High R θ l →
      (K.NoHigher μ n q (q • μ - θ) ∧ Restricted R ρ l) ∨ Multiplied R ρ l) :
    globalAffinity D := by
  refine sym_loss tr a.absolute h stable mv ?_
  intro θ l m t
  exact (test m t).imp_left fun d => ⟨d.1.small a.absolute h,d.2⟩

end SymbolComplex

end QINilpotent.PaperII
