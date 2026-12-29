module

public import QINilpotent.PaperII.Absolute.Finite

/-! Cyclicity and the adjoint relation identify the unique highest line in the first layer. -/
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
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem simple_of_test (h : w ∈ s₀.level n) (t : w ≠ 0) (k : s₀.singular w)
    (u : ∀ z ∈ s₀.level n, s₀.singular z → ⟪w,z⟫ = 0 → z = 0) :
    SimpleTop s₀.down (s₀.level n) w := by
  refine ⟨h,t,k,s₀.preserved n,s₀.preserved_up n,fun _ v => s₀.finite v,?_⟩
  intro z v b
  let c := ⟪w,z⟫ / ⟪w,w⟫
  refine ⟨c,sub_eq_zero.mp (u _ (Submodule.sub_mem _ v (Submodule.smul_mem _ c h)) ?_ ?_)⟩
  · intro o
    rw [map_sub,map_smul,k o,b o,smul_zero,sub_zero]
  have p : ⟪w,w⟫ ≠ 0 := mt inner_self_eq_zero.mp t
  rw [inner_sub_right,real_inner_smul_right,show c = _ / _ from rfl,div_mul_cancel₀ _ p,sub_self]

theorem simple_first (f : Frame (fullGroup H.horizontal) Y μ x) :
    SimpleTop s₀.down (s₀.level 0) (s₀.embed x) := by
  refine s₀.simple_of_test (s₀.initial.mpr ⟨x,start_le _ _ f.top,rfl⟩)
    (fun e => f.nonzero (s₀.embed_injective (e.trans (map_zero _).symm))) (s₀.top_raised f) ?_
  intro z v b q
  have t : s₀.level 0 ≤ (ℝ ∙ z)ᗮ := by
    refine s₀.cyclic f (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr q) ?_
    intro o y _
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [← ContinuousLinearMap.adjoint_inner_right,b _,inner_zero_right]
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (t v))

end Spectrum

end QINilpotent.PaperII.Higher
