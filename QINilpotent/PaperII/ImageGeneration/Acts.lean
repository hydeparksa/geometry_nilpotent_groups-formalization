module

public import QINilpotent.PaperII.ImageGeneration.Derived

/-! To check the action by derivations it suffices to check a generating set. -/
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

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] {f : V →ₗ[ℝ] W}

section
omit [FiniteDimensional ℝ V]

def acting (f : V →ₗ[ℝ] W) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | ∃ A, Acts f X A}
  zero_mem' := ⟨0,fun _ _ => by simp,fun _ => by simp⟩
  add_mem' := by
    rintro X Y ⟨A,a,b⟩ ⟨B,c,d⟩
    exact ⟨A+B,fun u v => by simp only [LinearMap.add_apply,a,c,add_lie,lie_add]; abel,
      fun v => by simp [b,d]⟩
  smul_mem' := by
    rintro t X ⟨A,a,b⟩
    exact ⟨t • A,fun u v => by simp [a,smul_lie,lie_smul,smul_add],fun v => by simp [b]⟩

theorem acting_closed (f : V →ₗ[ℝ] W) : BracketClosed (acting f) := by
  rintro X Y ⟨A,a,b⟩ ⟨B,c,d⟩
  refine ⟨A.comp B - B.comp A,fun u v => ?_,fun v => ?_⟩
  · simp only [LinearMap.sub_apply,LinearMap.comp_apply,a,c,map_add,sub_lie,lie_sub]
    abel
  change A (B (f v)) - B (A (f v)) = f (X (Y v) - Y (X v))
  rw [b,d,b,d,map_sub]

end

theorem action (h : Summit M Y μ x)
    (test : ∀ α ∈ nodes M Y, ∀ X ∈ rootSpace M T (-α), X ∈ acting f ∧ X† ∈ acting f) :
    ∀ X ∈ derived (alg M), ∃ A, Acts f X A :=
  fun _ m => derived_generated h (acting_closed f)
    (fun α a _ h => (test α a _ h).1) (fun α a X h => (test α a X h).2) m

end QINilpotent.PaperII.Images
