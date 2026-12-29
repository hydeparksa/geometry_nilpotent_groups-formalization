module

public import QINilpotent.PaperII.FirstProof.End

/-! Paper II, aff:main. The minimal-counterexample argument and the equivalence of the two formulations of the first kernel. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstProof
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Higher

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

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem first_iff (x : V) :
    x ∈ H.tensor.first ↔ ∀ z ∈ stratum e i 1, e.ad (i x) z = 0 := by
  rw [Triple.mem_first]
  constructor
  · intro h z hz
    rw [stratum] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,u,k,rfl⟩ := hy
      obtain ⟨w,rfl⟩ : u ∈ i.range := k
      exact h v w
    | zero => exact map_zero _
    | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
    | smul _ _ _ a => rw [map_smul,a,smul_zero]
  exact fun h v w => h _ (mem_next_stratum v (mem_first_stratum e i w))

include H in
theorem aff_main (hs : ∀ x : V, (∀ z ∈ stratum e i 1, e.ad (i x) z = 0) → x = 0) :
    globalAffinity D := by
  exact affinity H (bot_unique fun x hx => hs x ((first_iff H x).mp hx))

theorem all_ranks (c n : ℕ) : smallerRank.{u,v,w} c n := by
  intro G L V _ _ _ _ _ _ _ _ _ _ e D i H _ hs _
  exact H.global_iff.mp (affinity H hs)

end QINilpotent.PaperII.FirstProof
