module

public import QINilpotent.PaperII.SecondProof.End
public import QINilpotent.PaperII.Minimal.Kernel

/-! Paper II, aff:main, by the second proof via proper faces and relations. -/
@[expose] public section
namespace QINilpotent.PaperII.SecondProof
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open MeasureTheory Measure

universe u v w
variable {G : Type u} {L : Type v} {V : Type w} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)


theorem affinity (hs : H.tensor.first = ⊥) : globalAffinity D := by
  by_contra failure
  obtain ⟨M,_⟩ := H.minimal_of_failure hs failure
  exact no_minimal M

include H in
theorem aff_main (hs : ∀ x : V, (∀ z ∈ stratum e i 1, e.ad (i x) z = 0) → x = 0) :
    globalAffinity D := by
  exact affinity H (bot_unique fun x hx => hs x ((H.first_kernel_iff x).mp hx))

theorem all_ranks (c n : ℕ) : smallerRank.{u,v,w} c n := by
  intro G L V _ _ _ _ _ _ _ _ _ _ e D i H _ hs _
  exact H.global_iff.mp (affinity H hs)

end QINilpotent.PaperII.SecondProof
