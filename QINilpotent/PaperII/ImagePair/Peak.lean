module

public import QINilpotent.PaperII.ImagePair.Source

/-! A highest root gives a model whenever the two coroot values agree. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {a : ℕ} {m n₀ : ℝ}

namespace Pair
variable (p : Pair M Y μ x α β a m n₀) (l : UnitLowering M α X) (r' : UnitLowering M β Z)

structure HighestRoot (_p : Pair M Y μ x α β a m n₀) (ν : T →ₗ[ℝ] ℝ) : Prop where
  root : -ν ∈ adjointWeights M T
  tall : α Y < ν Y
  tall' : β Y < ν Y
  first : ν (coroot α) = m
  second : ν (coroot β) = n₀
  stop : -(α+ν) ∉ adjointWeights M T
  stop' : -(β+ν) ∉ adjointWeights M T

theorem flip (c : Chamber M Y) (u : ν ∈ adjointWeights M T) : -ν ∈ adjointWeights M T := by
  obtain ⟨A,b,h⟩ := mem_adjointWeights.mp u
  exact mem_adjointWeights.mpr ⟨_,c.torus.adj_root c.closed c.polar b,fun e =>
    h (by rw [← ContinuousLinearMap.adjoint_adjoint A,e,map_zero])⟩

theorem model (b : p.HighestRoot ν) (k : A ∈ rootSpace M T ν) :
    (p.source l r').Model A := by
  constructor
  · intro i
    change br ((pairOf X Z i)†) A = 0
    have d := p.torus.adj_root p.closed p.polar (letter l r' i).1
    rw [neg_neg] at d
    by_contra n
    have v := flip p.toChamber (mem_adjointWeights.mpr ⟨_,root_bracket p.closed d k,n⟩)
    exact p.cases (P := fun γ => -(γ+ν) ∉ adjointWeights M T) b.stop b.stop' _ (p.mem i) v
  intro i j
  change br (br ((pairOf X Z i)†) (pairOf X Z j)) A = _
  rw [p.middle l r']
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,k.2]
    cases i <;> simp [pairRules,pairOf,b.first,b.second]
  simp [pairRules,e]

end Pair

end QINilpotent.PaperII.Images
