module

public import QINilpotent.PaperII.MarkPair.Angles

/-! When there are two marks, a compact symmetry exchanges them and the marked edge is simple. -/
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
variable (a₀ : α ∈ nodes (fullGroup H.horizontal) Y)
    (l₀ : α ∈ active (fullGroup H.horizontal) Y μ)
    (b₀ : β ∈ nodes (fullGroup H.horizontal) Y)
    (m₀ : β ∈ active (fullGroup H.horizontal) Y μ) (n₀ : α ≠ β)
include a₀ l₀ b₀ m₀ n₀

theorem unique_pair (c : γ ∈ nodes (fullGroup H.horizontal) Y)
    (k : γ ∈ active (fullGroup H.horizontal) Y μ) : γ = α ∨ γ = β := by
  by_contra! p
  exact f.no_triangle a₀ b₀ c (f.adjacent r₀ b₀ m₀ a₀ l₀ n₀.symm)
    (f.adjacent r₀ c k a₀ l₀ p.1) (f.adjacent r₀ c k b₀ m₀ p.2)

theorem exchange : ∃ A, ∃ k : A ∈ operators (Mstar (fullGroup H.horizontal) Y),
    (mem_Mstar.mp k).1.twist α = β ∧ (mem_Mstar.mp k).1.twist β = α := by
  obtain ⟨A,k,v⟩ := f.moving r₀ a₀ l₀ b₀ m₀ n₀.symm
  have t := (f.unique_pair r₀ a₀ l₀ b₀ m₀ n₀ (node f.toChamber k a₀)
    (f.shifted_mark l₀ k)).resolve_left v
  refine ⟨A,k,t,(f.unique_pair r₀ a₀ l₀ b₀ m₀ n₀ (node f.toChamber k b₀)
    (f.shifted_mark m₀ k)).resolve_right ?_⟩
  intro u
  exact n₀ (twist_inj (mem_Mstar.mp k).1 (t.trans u.symm))

theorem single_edge : α (coroot β) = -1 ∧ β (coroot α) = -1 := by
  obtain ⟨A,k,t,_⟩ := f.exchange r₀ a₀ l₀ b₀ m₀ n₀
  have v := f.adjacent r₀ a₀ l₀ b₀ m₀ n₀
  have p := strict a₀.1 b₀.1 v
  have u := ne_of_positive a₀.1
  have w := ne_of_positive b₀.1
  have z := sharp_symm α β
  rw [evaluate w,evaluate u,same_length k t] at z
  have e := mul_right_cancel₀ (factor_pos w).ne' z
  obtain ⟨j,r,h⟩ := integer f.toChamber b₀.1 a₀.1 v
  rw [← e,r] at p
  have b : j*j < 4 := by exact_mod_cast p
  have c : j = 1 := by nlinarith
  rw [← e]
  exact ⟨by simp [c] at r; linarith,by simp [c] at r; linarith⟩

end Frame

end QINilpotent.PaperII.Higher
