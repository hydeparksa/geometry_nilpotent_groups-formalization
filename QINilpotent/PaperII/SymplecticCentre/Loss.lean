module

public import QINilpotent.PaperII.SymplecticCentre.Reaches

/-! The full loss of a pair of opposite vectors. -/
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

def returnLoss (α β γ : T →ₗ[ℝ] ℝ) := α+β+γ+β+α

omit [FiniteDimensional ℝ V] in
theorem return_full (α β γ : T →ₗ[ℝ] ℝ) : Wall.Full {α,β,γ} (returnLoss α β γ) := by
  have t := insert_full (insert_full (Wall.Full.single γ) β) α
  rw [show γ+β+α = α+β+γ by abel] at t
  exact (t.add (AddSubmonoid.subset_closure (by simp : β ∈ ({α,β,γ} : Set _)))).add
    (AddSubmonoid.subset_closure (by simp))

namespace Six
variable (d : Six M D μ α β γ x P Q R)
include d

theorem long : factor γ = 2 * factor α := by
  have w := d.path.double.ratio (ne_of_positive d.path.middle.1) (ne_of_positive d.path.right.1)
  rw [d.path.same]
  simpa using w.symm

theorem test : Trial μ α {α,β,γ} (returnLoss α β γ) := by
  refine ⟨return_full _ _ _,?_,?_⟩
  · simp only [returnLoss,map_add,d.mark.cost,d.mark.other d.path.middle d.path.first_ne.symm,
      d.mark.other d.path.right d.path.ends_ne.symm]
    ring
  intro δ m
  rw [evaluate (ne_of_positive (d.path.subset m).1) μ,
    evaluate (ne_of_positive (d.path.subset m).1) (returnLoss _ _ _),← mul_assoc]
  apply le_of_eq
  congr 1
  rcases m with rfl|rfl|rfl
  · norm_num [returnLoss,d.mark.value,d.aa,d.ab,d.ac]
  · norm_num [returnLoss,d.mb,d.ba,d.bb,d.bc]
  · norm_num [returnLoss,d.mc,d.ca,d.cb,d.cc]

theorem bound : ∀ δ ∈ ({α,β,γ} : Set _), factor δ ≤ 2 * factor α := by
  intro δ h
  have m : factor α ≤ 2 * factor α := by linarith [d.mark.pos]
  rcases h with rfl|rfl|rfl
  · exact m
  · rw [← d.path.same]; exact m
  · exact d.long.le

end Six

end QINilpotent.PaperII.Higher
