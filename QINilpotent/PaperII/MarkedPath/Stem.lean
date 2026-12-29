module

public import QINilpotent.PaperII.MarkedPath.Neighbour

/-! Follow the simple path from its marked end. The sum is a root, and only the tip can see an outside vertex. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}

structure Stem (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (γ η : T →ₗ[ℝ] ℝ) extends Sole M D μ α where
  subset : J ⊆ nodes M D
  start : α ∈ J
  tip : γ ∈ J
  lengths : ∀ δ ∈ J, factor δ = factor α
  full : Wall.Full J η
  root : η ∈ positive M D
  length : factor η = factor α
  price : μ (sharp T η) = factor α
  last : η (sharp T γ) = μ (sharp T γ) + factor α
  rest : ∀ δ ∈ J, δ ≠ γ → η (sharp T δ) = μ (sharp T δ)
  closed_off : ∀ δ ∈ J, δ ≠ γ → ∀ β ∈ nodes M D, β ∉ J → δ (sharp T β) = 0
  contact : ∀ β ∈ nodes M D, β ∉ J → η (sharp T β) = γ (sharp T β)
  initial : γ = α → J = {α}
  back : γ ≠ α → ∃ δ ∈ J, Bond γ δ 1 1 ∧ (δ = α → J = {α,γ})

theorem Sole.stem (s : Sole M D μ α) : Stem M D μ α {α} α α where
  toSole := s
  subset := singleton_subset_iff.mpr s.node
  start := mem_singleton _
  tip := mem_singleton _
  lengths _ h := by rw [mem_singleton_iff.mp h]
  full := Wall.Full.single _
  root := s.node.1
  length := rfl
  price := s.cost
  last := by rw [s.cost]; unfold factor; ring
  rest _ h n := (n (mem_singleton_iff.mp h)).elim
  closed_off _ h n := (n (mem_singleton_iff.mp h)).elim
  contact _ _ _ := rfl
  initial _ := rfl
  back n := (n rfl).elim

namespace Stem
variable (s : Stem M D μ α J γ η)
include s

theorem end_node : γ ∈ nodes M D := s.subset s.tip

theorem end_ne : γ ≠ 0 := ne_of_positive s.end_node.1

theorem end_length : factor γ = factor α := s.lengths _ s.tip

theorem head_weight : μ (coroot η) = 1 := by
  have t := s.price
  rw [evaluate (ne_of_positive s.root),s.length] at t
  exact mul_right_cancel₀ s.pos.ne' (t.trans (one_mul _).symm)

theorem width : Trial μ α J (η+η) where
  full := s.full.add s.full.mem
  cost := by rw [map_add,map_add,s.price,two_mul]
  test β b := by
    rw [LinearMap.add_apply,two_mul]
    by_cases n : β = γ
    · subst β; rw [s.last]; linarith [s.pos]
    rw [s.rest β b n]

end Stem

end QINilpotent.PaperII.Higher
