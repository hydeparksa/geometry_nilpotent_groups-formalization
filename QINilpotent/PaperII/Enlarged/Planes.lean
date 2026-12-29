module

public import QINilpotent.PaperII.Enlarged.Orthogonal

/-! The tangent space, its enlargement by the trace, and the space retained by projection. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}

noncomputable def tangentPlane (x : V) := ℝ ∙ x ⊔ LinearMap.range (d.lowerOne x)

noncomputable def enlarged (b : OrthonormalBasis I ℝ U) (x : V) :=
  d.tangentPlane x ⊔ ℝ ∙ d.shell b x

noncomputable def mixedSet (x : V) : Set V :=
  {z | ∃ u v, ⟪u,v⟫ = 0 ∧ z = d.lower u (d.lower v x)}

noncomputable def retained (x : V) :=
  d.tangentPlane x ⊔ Submodule.span ℝ (d.mixedSet x)

theorem mem_tangentPlane : y ∈ d.tangentPlane x ↔ ∃ s : ℝ, ∃ u, y = s • x + d.lower u x := by
  constructor
  · intro a
    obtain ⟨_,m,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp m
    exact ⟨s,u,rfl⟩
  rintro ⟨s,u,rfl⟩
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨s,rfl⟩) ⟨u,rfl⟩

theorem mem_enlarged (b : OrthonormalBasis I ℝ U) :
    y ∈ d.enlarged b x ↔ ∃ z ∈ d.tangentPlane x, ∃ t : ℝ, y = z + t • d.shell b x := by
  constructor
  · intro a
    obtain ⟨z,m,_,n,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp n
    exact ⟨z,m,t,rfl⟩
  rintro ⟨z,m,t,rfl⟩
  exact Submodule.add_mem_sup m (Submodule.mem_span_singleton.mpr ⟨t,rfl⟩)

theorem tangent_top (x : V) : x ∈ d.tangentPlane x :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

theorem tangent_first (x : V) (u : U) : d.lower u x ∈ d.tangentPlane x :=
  Submodule.mem_sup_right ⟨u,rfl⟩

theorem tangent_le_enlarged (b : OrthonormalBasis I ℝ U) (x : V) : d.tangentPlane x ≤ d.enlarged b x :=
  le_sup_left

theorem tangent_le_retained (x : V) : d.tangentPlane x ≤ d.retained x := le_sup_left

theorem enlarged_shell (b : OrthonormalBasis I ℝ U) (x : V) : d.shell b x ∈ d.enlarged b x :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem retained_mixed (x : V) (a : ⟪u,v⟫ = 0) : d.lower u (d.lower v x) ∈ d.retained x :=
  Submodule.mem_sup_right (Submodule.subset_span (show _ ∈ d.mixedSet x from ⟨u,v,a,rfl⟩))

end Data

end QINilpotent.PaperII.RankOne
