module

public import QINilpotent.PaperII.Strings.Skew

/-! Jacobi on three cyclic permutations gives the action
of the neutral rotations, including the term at twice the root. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

theorem mixed (h : α ≠ 0) (b : Z ∈ rootSpace G T (-α)) (X Y : V →L[ℝ] V) :
    br (br (X†) Y) Z = br (rotation α X Y) Z - 2 • (dot α X Y • Z) := by
  rw [rotation,map_sub br,LinearMap.sub_apply,map_smul br,LinearMap.smul_apply,
    lower_relation h b,neg_smul,two_smul ℝ,smul_neg,smul_add,two_smul]
  abel

theorem jacobi (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) (g : Z ∈ rootSpace G T (-α)) :
    br (X†) (br Y Z) =
      (br (rotation α X Y) Z - 2 • (dot α X Y • Z)) +
      (br (rotation α Z X) Y + 2 • (dot α X Z • Y)) := by
  rw [br_jacobi,br_skew Y,mixed h g,mixed h b,skew c h a g,map_neg br,LinearMap.neg_apply]
  abel

theorem action (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) (g : Z ∈ rootSpace G T (-α)) :
    (2 : ℝ) • br (rotation α X Y) Z =
      4 • (dot α Y Z • X - dot α X Z • Y) +
      (br (X†) (br Y Z) + br (Y†) (br Z X) - br (Z†) (br X Y)) := by
  rw [jacobi c h a b g,jacobi c h b g a,jacobi c h g a b,
    dot_symm α Z Y,dot_symm α Z X,dot_symm α Y X,two_smul]
  abel

def Reduced (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) :=
  -(α+α) ∉ adjointWeights G T

theorem Reduced.commute (r : Reduced G α) (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) : br X Y = 0 := by
  by_contra n
  exact r (mem_adjointWeights.mpr ⟨_,by rw [neg_add]; exact root_bracket c.closed a b,n⟩)

theorem mult_reduced (c : Chamber G D) (h : α ≠ 0) (r : Reduced G α)
    (a : X ∈ rootSpace G T (-α)) (b : Y ∈ rootSpace G T (-α)) (g : Z ∈ rootSpace G T (-α)) :
    br (rotation α X Y) Z = (2 : ℝ) • (dot α Y Z • X - dot α X Z • Y) := by
  have e := action c h a b g
  rw [r.commute c b g,r.commute c g a,r.commute c a b,map_zero,map_zero,map_zero] at e
  apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [e,two_smul,two_smul]
  abel

end QINilpotent.PaperII.Strings
