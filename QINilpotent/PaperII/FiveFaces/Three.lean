module

public import QINilpotent.PaperII.FiveFaces.Pair

/-! The ordered three-node path gives the two rank-three matrices. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {p q m n k₁ : ℕ}

namespace Listing

theorem triple_matrix (d : Listing M D μ (Fin 3)) (r : d.root = ![α,β,γ])
    (b : Chain3 M D α β γ p q) (u : μ (coroot α) = (m:ℝ)) (v : μ (coroot β) = (n:ℝ))
    (w : μ (coroot γ) = (k₁:ℝ)) :
    d.matrix.bond = border ![m,n,k₁] (three p q) := by
  have a := ne_of_positive b.left.1
  have g := ne_of_positive b.middle.1
  have h := ne_of_positive b.right.1
  have s : α (coroot γ) = 0 := by rw [coroot,map_smul,b.apart,smul_zero]
  have t : γ (coroot α) = 0 := by rw [coroot,map_smul,sharp_symm,b.apart,smul_zero]
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => fin_cases j <;> simp [matrix,border,label,r,u,v,w]
  | some i =>
    cases j with
    | none => fin_cases i <;> simp [matrix,border,label,r,u,v,w]
    | some j =>
      fin_cases i <;> fin_cases j <;>
        norm_num [matrix,border,Table.three,links,r,b.single.left,b.single.right,
          b.double.left,b.double.right,s,t,coroot_value a,coroot_value g,coroot_value h]

end Listing

end QINilpotent.PaperII.Higher
