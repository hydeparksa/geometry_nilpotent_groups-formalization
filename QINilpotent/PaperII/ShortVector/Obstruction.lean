module

public import QINilpotent.PaperII.ShortVector.Action

/-! An extension would have a nonzero central element, which then commutes with the entire even part by Jacobi. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {W : Type*} [LieRing W] [LieAlgebra ℝ W] {P : PeriodicModel.Pair ℝ W}
open OrthogonalModel SymbolLoss Images
open scoped Submodule

namespace PairModel
variable (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (g : μ (coroot α) = r)

theorem impossible (s : SimpleEven P)
    (gen : ∀ Z : Submodule ℝ W, (∀ a ∈ P.P, ∀ b ∈ P.P, ⁅a,b⁆ ∈ Z) → P.k ≤ Z)
    (m : Extends H (image f d h g)) : False := by
  have n : image f d h g x ≠ 0 := by
    intro e
    apply f.live
    rw [← f.top d h g,← image_eq,e]
    rfl
  obtain ⟨z,l,w⟩ := Images.central_element H m n
  have p (a) (k : a ∈ P.P) : ⁅a,z.val⁆ = 0 := by
    obtain ⟨v,e⟩ := (f.equiv d h g).surjective ⟨a,k⟩
    rw [← show (image f d h g v).val = a from congrArg Subtype.val e]
    exact congrArg Subtype.val (w v)
  obtain ⟨u,a⟩ := d.parameter
  apply l
  apply Subtype.ext
  apply zero f s (by rw [← g]; exact (d.mark_positive h).ne') a z.property
  have k := gen (LinearMap.ker (LieAlgebra.ad ℝ W z.val))
    (fun X t Y r => show ⁅z.val,⁅X,Y⁆⁆ = 0 by
      rw [← lie_skew,lie_lie,p _ t,p _ r,lie_zero,lie_zero,sub_zero,neg_zero])
  intro X e
  rw [← lie_skew,show ⁅z.val,X⁆ = 0 from k e,neg_zero]

end PairModel

end QINilpotent.PaperII.Short
