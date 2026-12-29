module

public import QINilpotent.PaperII.SymplecticFace.Steps

/-! Choose the simple lowerings in the standard symplectic diagram and follow the six weights. -/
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
    {z : V} {P Q R : V →L[ℝ] V}

structure Six (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α β γ : T →ₗ[ℝ] ℝ)
    (x : V) (P Q R : V →L[ℝ] V) : Prop where
  frame : Frame M D μ x
  mark : Sole M D μ α
  path : Chain3 M D α β γ 2 1
  one : UnitLowering M α P
  two : UnitLowering M β Q
  three : UnitLowering M γ R

namespace Six
variable (d : Six M D μ α β γ x P Q R)
include d
open ShortString

theorem w₁ : P x ∈ hSpace T (μ-α) := lower d.one d.frame.top
theorem w₂ : Q (P x) ∈ hSpace T (μ-α-β) := lower d.two d.w₁
theorem w₃ : R (Q (P x)) ∈ hSpace T (μ-α-β-γ) := lower d.three d.w₂
theorem w₄ : Q (R (Q (P x))) ∈ hSpace T (μ-α-β-γ-β) := lower d.two d.w₃
theorem w₅ : P (Q (R (Q (P x)))) ∈ hSpace T (μ-α-β-γ-β-α) := lower d.one d.w₄

theorem ab : β (coroot α) = -1 := by simpa using d.path.single.left
theorem ba : α (coroot β) = -1 := by simpa using d.path.single.right
theorem bc : γ (coroot β) = -2 := by simpa using d.path.double.left
theorem cb : β (coroot γ) = -1 := by simpa using d.path.double.right

theorem ac : γ (coroot α) = 0 := by
  rw [coroot,map_smul,sharp_symm,d.path.apart,smul_zero]

theorem ca : α (coroot γ) = 0 := by
  rw [coroot,map_smul,d.path.apart,smul_zero]

theorem mb : μ (coroot β) = 0 := d.mark.inactive d.path.middle d.path.first_ne.symm
theorem mc : μ (coroot γ) = 0 := d.mark.inactive d.path.right d.path.ends_ne.symm

theorem aa : α (coroot α) = 2 := coroot_value d.mark.ne
theorem bb : β (coroot β) = 2 := coroot_value (ne_of_positive d.path.middle.1)
theorem cc : γ (coroot γ) = 2 := coroot_value (ne_of_positive d.path.right.1)

end Six

end QINilpotent.PaperII.Higher
