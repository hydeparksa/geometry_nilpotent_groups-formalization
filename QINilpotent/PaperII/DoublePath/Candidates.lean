module

public import QINilpotent.PaperII.DoublePath.Extension

/-! Concrete marked diagrams in the order of the table in split:five, with one symplectic case still to exclude. -/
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

structure Chain3 (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α β γ : T →ₗ[ℝ] ℝ)
    (p q : ℕ) : Prop where
  left : α ∈ nodes M D
  middle : β ∈ nodes M D
  right : γ ∈ nodes M D
  single : Bond α β 1 1
  double : Bond β γ p q
  apart : α (sharp T γ) = 0

structure TripleEdge (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α β : T →ₗ[ℝ] ℝ) : Prop where
  short : α ∈ nodes M D
  long : β ∈ nodes M D
  bond : Bond α β 3 1
  whole : nodes M D = {α,β}

inductive Five (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) : Prop
  | adjoint {α β : T →ₗ[ℝ] ℝ} (u : α ∈ nodes M D) (v : β ∈ nodes M D) (m : α ∈ active M D μ)
      (n : β ∈ active M D μ) (e : Bond α β 1 1) : Five M D μ
  | spin {α β γ : T →ₗ[ℝ] ℝ} (s : Sole M D μ γ) (p : Chain3 M D α β γ 1 2) : Five M D μ
  | primitive {α β γ : T →ₗ[ℝ] ℝ} (s : Sole M D μ β) (p : Chain3 M D α β γ 2 1) : Five M D μ
  | short {α β : T →ₗ[ℝ] ℝ} (s : Sole M D μ α) (p : TripleEdge M D α β) : Five M D μ
  | long {α β : T →ₗ[ℝ] ℝ} (s : Sole M D μ β) (p : TripleEdge M D α β) : Five M D μ

def Candidates (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) :=
  Five M D μ ∨ ∃ α β γ, Sole M D μ α ∧ Chain3 M D α β γ 2 1

end QINilpotent.PaperII.Higher
