module

public import QINilpotent.PaperII.MarkPair.Commutation

/-! Distinct marked nodes are adjacent. The loss of the opposite corner cannot be a root. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀

theorem adjacent (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (l : α ∈ active (fullGroup H.horizontal) Y μ)
    (b : β ∈ nodes (fullGroup H.horizontal) Y)
    (m : β ∈ active (fullGroup H.horizontal) Y μ) (n : α ≠ β) : α (sharp T β) < 0 := by
  apply lt_of_le_of_ne (nonpos f.toChamber a b n)
  intro w
  have o := (sharp_symm β α).trans w
  let J := ({α,β} : Set (T →ₗ[ℝ] ℝ))
  have j : J ⊆ nodes (fullGroup H.horizontal) Y := Set.insert_subset a (singleton_subset_iff.mpr b)
  have g : α ∈ J := by simp [J]
  have k : β ∈ J := by simp [J]
  have u := AddSubmonoid.subset_closure g
  have v := AddSubmonoid.subset_closure k
  have full : Wall.Full J (α+β) := by
    refine ⟨add_mem u v,?_⟩
    rintro γ (rfl|rfl)
    · exact ⟨_,v,rfl⟩
    exact ⟨_,u,add_comm _ _⟩
  have t := f.reflect_one a f.highest.occurs (f.mark_one r₀ a l)
  have s := f.reflect_one b f.highest.occurs (f.mark_one r₀ b m)
  have z : μ-(α+β) ∈ hWeights T := by
    rw [← sub_sub]
    apply f.reflect_one b t
    rw [LinearMap.sub_apply,f.mark_one r₀ b m,show α (coroot β) = 0 by
      rw [coroot,map_smul,w,smul_zero],sub_zero]
  apply f.no_sum a b o
  refine f.full_support r₀ j (f.orthogonal_face r₀ a l b m o) l g full z ?_
  rintro γ (rfl|rfl)
  · exact ⟨_,⟨0,zero_mem _,(add_zero _).symm⟩,fun e => ne_of_positive b.1 (add_eq_left.mp e),t⟩
  exact ⟨_,⟨0,zero_mem _,(add_zero _).symm⟩,fun e => ne_of_positive a.1 (add_eq_right.mp e),s⟩

end Frame

end QINilpotent.PaperII.Higher
