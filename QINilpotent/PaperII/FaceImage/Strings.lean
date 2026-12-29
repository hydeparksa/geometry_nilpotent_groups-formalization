module

public import QINilpotent.PaperII.IndexedFace.Choice
public import QINilpotent.PaperII.SerreImage.Pieces

/-! The Serre relations between old vertices follow from the commutator strings. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)

theorem old_string (n : j ≠ l) (u : UnitLowering M (d.root j) X)
    (v : UnitLowering M (d.root l) Y) : (br X ^ (d.links j l + 1)) Y = 0 := by
  obtain ⟨k,t,_,w⟩ := (u.commutator d.toChamber (d.ne j)).top (v.1.2 (coroot (d.root j)))
    (different_nodes d.toChamber (d.node j) (d.node l) (d.inj.ne n) u.1 v.1) v.ne
  have b : d.links j l = k := by exact_mod_cast (d.links_eq n).trans t
  rwa [b]

end Listing

end QINilpotent.PaperII.Higher
