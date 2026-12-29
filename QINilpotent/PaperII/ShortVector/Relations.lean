module

public import QINilpotent.PaperII.ShortVector.Obstruction
public import QINilpotent.PaperII.ShortQuadratic.Theorem

/-! On the matrix side it suffices to test the first descendant of the chosen highest vector. -/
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

theorem quadratic (m : ∀ u, ⁅f.p,⁅f.F u,f.p⁆⁆ = 0)
    (γ) (a : γ ∈ nodes (fullGroup H.horizontal) Y)
    (v) (b : v ∈ hSpace T μ) (w) (c : w ∈ hSpace T (μ - γ)) :
    ⁅image f d h g v,image f d h g w⁆ = 0 := by
  obtain ⟨t,rfl⟩ := h.scalar b
  rw [map_smul,smul_lie]
  apply smul_eq_zero_of_right
  let L := (LieAlgebra.ad ℝ (algebra P) (image f d h g x)).comp (image f d h g)
  change w ∈ LinearMap.ker L
  apply first_descendants h a _ c
  intro β e X n
  obtain ⟨u,rfl⟩ := lowerings d e n
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change ⁅(f.equiv d h g x).val,(f.equiv d h g (d.lower u x)).val⁆ = 0
  rw [f.lower d h g,f.top d h g,m]

theorem cubic (m : ∀ u, ⁅f.p,⁅f.p,⁅f.F u,f.p⁆⁆⁆ = 0)
    (γ) (a : γ ∈ nodes (fullGroup H.horizontal) Y)
    (v) (b : v ∈ hSpace T μ) (w) (c : w ∈ hSpace T (μ - γ)) :
    ⁅image f d h g v,⁅image f d h g v,image f d h g w⁆⁆ = 0 := by
  obtain ⟨t,rfl⟩ := h.scalar b
  rw [map_smul,smul_lie,smul_lie,lie_smul]
  apply smul_eq_zero_of_right
  apply smul_eq_zero_of_right
  let A := LieAlgebra.ad ℝ (algebra P) (image f d h g x)
  let L := A.comp (A.comp (image f d h g))
  change w ∈ LinearMap.ker L
  apply first_descendants h a _ c
  intro β e X n
  obtain ⟨u,rfl⟩ := lowerings d e n
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change ⁅(f.equiv d h g x).val,⁅(f.equiv d h g x).val,(f.equiv d h g (d.lower u x)).val⁆⁆ = 0
  rw [f.lower d h g,f.top d h g,m]

end PairModel

end QINilpotent.PaperII.Short
