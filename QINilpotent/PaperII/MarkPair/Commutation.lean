module

public import QINilpotent.PaperII.MarkPair.Square

/-! The face on two orthogonal marked nodes commutes by differentiating the two wall relations. -/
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

omit r₀ [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem from_top (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (z : piece μ J ≤ Path.central e i x) : Path.Commutes e i (piece μ J) := by
  apply Path.from_top f.toGenerated j
  intro u m v n
  obtain ⟨s,rfl⟩ := f.scalar m
  have t : e.ad (i x) (i v) = 0 := z n
  change e.ad (i (s • x)) (i v) = 0
  rw [map_smul,map_smul e.ad,smul_apply,t,smul_zero]

theorem double_lower (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (b : β ∈ nodes (fullGroup H.horizontal) Y)
    (p : X ∈ rootSpace (fullGroup H.horizontal) T (-α))
    (q : A ∈ rootSpace (fullGroup H.horizontal) T (-β)) (w : Commute X A) :
    e.ad (i x) (i (X (A x))) = 0 := by
  have u := Path.derivative p.1 (f.first_relation r₀ b q)
  have v := Path.derivative q.1 (f.first_relation r₀ a p)
  rw [ExpChart.ad_skew H.smooth (i (A x)),← show X (A x) = A (X x) from DFunLike.congr_fun w x] at v
  apply (smul_eq_zero.mp (show (2:ℝ) • e.ad (i x) (i (X (A x))) = 0 by
    rw [two_smul]
    linear_combination (norm := abel) u + v)).resolve_left
  norm_num

theorem orthogonal_face (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (l : α ∈ active (fullGroup H.horizontal) Y μ)
    (b : β ∈ nodes (fullGroup H.horizontal) Y)
    (m : β ∈ active (fullGroup H.horizontal) Y μ)
    (o : β (sharp T α) = 0) : Path.Commutes e i (piece μ {α,β}) := by
  obtain ⟨X,p⟩ := unit_exists a.1
  obtain ⟨A,q⟩ := unit_exists b.1
  have w : Commute X A := sub_eq_zero.mp (orthogonal_nodes f.toChamber a b o p.1 q.1)
  exact f.from_top (Set.insert_subset a (singleton_subset_iff.mpr b))
    (f.square_le a b p q w (f.simple_square a (f.mark_one r₀ a l) p)
      (f.simple_square b (f.mark_one r₀ b m) q) (ExpChart.ad_self H.smooth _)
      (f.first_relation r₀ a p.1) (f.first_relation r₀ b q.1) (f.double_lower r₀ a b p.1 q.1 w))

end Frame

end QINilpotent.PaperII.Higher
