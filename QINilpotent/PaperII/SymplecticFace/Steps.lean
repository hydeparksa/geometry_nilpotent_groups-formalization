module

public import QINilpotent.PaperII.SimpleSign.Three

/-! The length-zero and length-one strings used to construct the standard symplectic face. -/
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

namespace ShortString

variable (c : Chamber M D) (a₀ : α ∈ nodes M D) (u₀ : UnitLowering M α X)
include c a₀ u₀

theorem stop (m : x ∈ hSpace T ν) (z : (X†) x = 0) (h : ν (coroot α) = 0) :
    X x = 0 := by
  by_cases n : x = 0
  · rw [n,map_zero]
  obtain ⟨k,e,_,t⟩ := u₀.length c (ne_of_positive a₀.1) (mem_hSpace.mp m _) z n
  have b : k = 0 := by exact_mod_cast e.symm.trans h
  subst k
  simpa using t

theorem next (m : x ∈ hSpace T ν) (z : (X†) x = 0) (h : ν (coroot α) = 1) :
    (X†) (X x) = x ∧ X (X x) = 0 := by
  have a := apply_br (u₀.sl2 c (ne_of_positive a₀.1)) x
  rw [z,map_zero,mem_hSpace.mp m,h,one_smul,zero_add] at a
  refine ⟨a,?_⟩
  by_cases n : x = 0
  · rw [n,map_zero,map_zero]
  obtain ⟨k,e,_,t⟩ := u₀.length c (ne_of_positive a₀.1) (mem_hSpace.mp m _) z n
  have b : k = 1 := by exact_mod_cast e.symm.trans h
  subst k
  rw [show 1+1 = (2:ℕ) from rfl,pow_two,mul_apply_eq_comp] at t
  exact t

theorem cross (b : β ∈ nodes M D) (v : UnitLowering M β Y) (n : α ≠ β) (x : V) :
    (X†) (Y x) = Y ((X†) x) := by
  simpa using apply_br (different_nodes c a₀ b n u₀.1 v.1) x

omit c a₀ in
theorem lower (m : x ∈ hSpace T ν) : X x ∈ hSpace T (ν-α) := by
  rw [sub_eq_add_neg]
  exact root_shift u₀.1 m

end ShortString

end QINilpotent.PaperII.Higher
