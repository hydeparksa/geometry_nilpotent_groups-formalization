module

public import QINilpotent.PaperII.Rotations.Table

/-! The image on the short parameter space coincides with the
skew normaliser. All of it is realised by actual neutral elements
of the Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

theorem Pair.full_image : d.system.image = d.system.normaliser := by
  rcases d.multiplicities with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,p⟩
  · exact (d.row_one r).full
  · exact (d.row_three r).full
  · exact (d.row_seven r p).1

theorem Pair.neutral_image :
    LinearMap.range (onRoot d.closed α) = d.system.normaliser := by
  refine le_antisymm d.neutral_le ?_
  rw [← d.full_image]
  exact d.image_le

theorem Pair.realise {A : Module.End ℝ (rootSpace G T (-α))} (h : A ∈ d.system.normaliser) :
    ∃ B : skewCentraliser G T, ∀ X : rootSpace G T (-α), br B.val X.val = (A X).val := by
  rw [← d.neutral_image] at h
  obtain ⟨B,rfl⟩ := h
  exact ⟨B,fun _ => rfl⟩

end QINilpotent.PaperII.DoubleWall
