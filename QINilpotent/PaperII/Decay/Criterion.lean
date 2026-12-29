module

public import QINilpotent.PaperII.Decay.Rescale

/-! Paper II, red:energy and red:normalenergy. The subgroup conclusion
uses a right coset. The only component condition needed in the proof
is membership of the identity component. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
include μ

open Energy

variable {M : Subgroup (V ≃ₗ[ℝ] V)}
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (N : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))

theorem rigidity (hs : H.tensor.first = ⊥) (hn : Projected.noRankOne N)
    (hm : ContainsComponent H M) (ht : HasTests H v N M) :
    constrainedRigidity μ H.horizontal M := by
  have h := ht.caccioppoli H v N μ hm hn
  exact bounded_of_estimates H μ h (fun K J => red_decay H μ hs (h K J))

theorem red_energy (hs : H.tensor.first = ⊥) (hn : Projected.noRankOne N)
    (ht : HasTests H v N (fullGroup H.horizontal)) : globalAffinity D :=
  global_on_full H μ (rigidity H μ v N hs hn (contains_full H) ht)

theorem red_normalenergy (hs : H.tensor.first = ⊥) (hn : Projected.noRankOne N)
    (hm : ContainsComponent H M) (ht : HasTests H v N M)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hc : cosetBlocks μ H.horizontal M B) : gradedAffine D B :=
  affine_on_coset H μ (rigidity H μ v N hs hn hm ht) hf hi hc

end QINilpotent.PaperII.Decay
