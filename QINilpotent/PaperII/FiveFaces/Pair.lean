module

public import QINilpotent.PaperII.FiveFaces.Enumeration

/-! Read the two-node augmented Cartan matrices directly from the ordered roots and highest labels. -/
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

theorem datum_eq {A B : Serre.Datum ι} (h : A.bond = B.bond) : A = B := by
  cases A
  cases B
  simp_all

theorem read_marks (d : Listing M D μ ι) {A : Serre.Datum (Option ι)}
    {q : ι → ℕ} (e : d.matrix = A) (p : ∀ i, A.bond none (some i) = q i) : d.label = q := by
  funext i
  rw [← p,← e]
  rfl

theorem pair_matrix (d : Listing M D μ (Fin 2)) (r : d.root = ![α,β])
    (b : Bond α β p q) (u : μ (coroot α) = (m:ℝ)) (v : μ (coroot β) = (n:ℝ)) :
    d.matrix.bond = border ![m,n] (two p q) := by
  have a : α ≠ 0 := by simpa [r] using d.ne 0
  have g : β ≠ 0 := by simpa [r] using d.ne 1
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => fin_cases j <;> simp [matrix,border,label,r,u,v]
  | some i =>
    cases j with
    | none => fin_cases i <;> simp [matrix,border,label,r,u,v]
    | some j =>
      fin_cases i <;> fin_cases j <;>
        norm_num [matrix,border,two,links,r,b.left,b.right,coroot_value a,coroot_value g]

end Listing

end QINilpotent.PaperII.Higher
