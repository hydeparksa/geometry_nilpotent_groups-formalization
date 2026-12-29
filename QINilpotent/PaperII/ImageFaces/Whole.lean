module

public import QINilpotent.PaperII.ImageFaces.Marks

/-! Each deletion loses the bottom weight as well as a simple descendant. On a proper face this would make the doubled loss a root. -/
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
open Higher

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}

namespace Both
variable (d : Both M Y μ x α β)
include d

omit d [FiniteDimensional ℝ V] in
theorem double_full (α β : T →ₗ[ℝ] ℝ) : Wall.Full {α,β} (α+β+(α+β)) := by
  have t := insert_full (Wall.Full.single β) α
  rw [add_comm β α] at t
  exact t.add t.mem

theorem wide : FaceOrbit.Wide M Y μ {α,β} := by
  refine d.frame.wide_of_full d.subset (double_full α β) d.bottom ?_
  intro γ k
  have m : μ (coroot γ) = 1 := by
    rcases k with rfl|rfl
    · exact d.first
    exact d.second
  have t := mirror_weight d.frame.toChamber (d.subset k).1 d.frame.highest.occurs
  rw [mirror,m,one_smul] at t
  refine ⟨γ,⟨0,zero_mem _,(add_zero γ).symm⟩,?_,t⟩
  have h := d.left.1.1
  have f := d.right.1.1
  intro b
  have r := DFunLike.congr_fun b Y
  simp only [LinearMap.add_apply] at r
  rcases k with rfl|rfl <;> linarith

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {i : V →ₗ[ℝ] L}

theorem whole (p : properFaces e i M Y μ x) : nodes M Y = {α,β} := by
  apply all_nodes (μ := μ) d.frame.toChamber d.subset
  by_contra v
  obtain ⟨u,h,n⟩ := mem_weights.mp d.bottom
  have r := (p _ d.subset ⟨_,Set.mem_insert _ _,d.marked⟩ v).2 d.wide
  obtain ⟨A,a,b⟩ := r _ (double_full α β) u h
  exact d.absent (mem_adjointWeights.mpr ⟨A,a,fun t => n (by rw [← b,t]; rfl)⟩)

end Both

end QINilpotent.PaperII.Images
