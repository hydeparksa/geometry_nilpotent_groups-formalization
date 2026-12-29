module

public import QINilpotent.PaperII.Opposite.Cyclic

/-! A palindromic lowering word pairs to zero with a singular alternating form. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem palindrome (h : s₀.singular z) (p : Palindrome d.matrix r₁) (w : W) :
    ⟪s₀.product w (s₀.along r₁ w),z⟫ = 0 := by
  induction p generalizing w with
  | empty => change ⟪s₀.product w w,z⟫ = 0; rw [s₀.alternating,inner_zero_left]
  | swap o l k =>
    change ⟪s₀.product w (s₀.down o (s₀.down l w)),z⟫ = 0
    have r := s₀.transfer h o w (s₀.down l w)
    rw [s₀.commute_down k,s₀.transfer h l,s₀.skew (s₀.down o w),inner_neg_left] at r
    rw [s₀.commute_down k,s₀.transfer h l]
    linarith
  | around o p ih =>
    change ⟪s₀.product w (s₀.down o (s₀.along _ w)),z⟫ = 0
    rw [s₀.transfer h,s₀.append]
    exact neg_eq_zero.mpr (ih (s₀.down o w))

def radical (z : W) (n : ℕ) : Submodule ℝ W where
  carrier := {u | ∀ w ∈ s₀.level n, ⟪s₀.product u w,z⟫ = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun a b w h => by
    rw [map_add,LinearMap.add_apply,inner_add_left,a _ h,b _ h,add_zero]
  smul_mem' := fun r _ a w h => by
    rw [map_smul,LinearMap.smul_apply,real_inner_smul_left,a _ h,mul_zero]

theorem from_top (f : Frame (fullGroup H.horizontal) Y μ x) (h : s₀.singular z)
    (u : z ∈ s₀.level (n+1)) (p : ∀ w ∈ s₀.level n, ⟪s₀.product (s₀.embed x) w,z⟫ = 0) :
    z = 0 := by
  have t : s₀.level 0 ≤ s₀.radical z n := by
    refine s₀.cyclic f p ?_
    intro o y b w a
    have g : s₀.down o w ∈ s₀.level n :=
      s₀.stable (d.lowering o).1.1 (d.lower_face o) a
    exact neg_eq_zero.mp ((s₀.transfer h o y w).symm.trans (b _ g))
  have g : s₀.level (n+1) ≤ (ℝ ∙ z)ᗮ := by
    refine s₀.next_le ?_
    intro y b w a
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (t b _ a)
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (g u))

end Spectrum

end QINilpotent.PaperII.Higher
