module

public import QINilpotent.PaperII.MarkedPath.Incident

/-! A triple bond is isolated. Any neighbour of a double bond is simple. -/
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

namespace Frame
variable (f : Frame M D μ x) (u₀ : α ∈ nodes M D) (v₀ : β ∈ nodes M D)
    (w₀ : γ ∈ nodes M D) (m₀ : β (sharp T α) < 0) (n₀ : γ (sharp T α) < 0)
    (k₀ : β ≠ γ)
include f u₀ v₀ w₀ m₀ n₀ k₀

theorem limit (m : Bond α β a b) :
    a*b = 1 ∨ (a*b = 2 ∧ Bond α γ 1 1) ∨ a*b = 0 := by
  have t := f.outer u₀ v₀ w₀ m₀ n₀ k₀
  rcases bonds f.toChamber u₀ w₀ n₀ with h|h|h|h|h <;>
    have s := incident u₀ v₀ w₀ t m h
  · have l : a*b = 0 ∨ a*b = 1 ∨ a*b = 2 := by omega
    tauto
  all_goals omega

theorem beside_double (m : Bond α β a b) (p : a*b = 2) : Bond α γ 1 1 := by
  have s := f.limit u₀ v₀ w₀ m₀ n₀ k₀ m
  rw [p] at s
  simpa using s

theorem beside_triple (m : Bond α β a b) (p : a*b = 3) : False := by
  have s := f.limit u₀ v₀ w₀ m₀ n₀ k₀ m
  rw [p] at s
  simp at s

end Frame

end QINilpotent.PaperII.Higher
