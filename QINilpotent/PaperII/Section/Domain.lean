module

public import QINilpotent.PaperII.Section.Open
public import Mathlib.Topology.TietzeExtension

/-! Invariance of domain on a neighbourhood. On a smaller closed ball
extend both the map and its inverse by Tietze, then apply the local
degree calculation. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric MeasureTheory Measure Degree
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}

theorem domain {U : Set L} (n : U ∈ 𝓝 x) (h : ContinuousOn s U) (j : InjOn s U) :
    s '' U ∈ 𝓝 (s x) := by
  let : TietzeExtension L :=
    TietzeExtension.of_homeo (finBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨r,p,m⟩ := nhds_basis_closedBall.mem_iff.mp n
  let K := closedBall x r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  let f : C(K,L) := ⟨K.domRestrict s, continuousOn_iff_continuous_domRestrict.mp (h.mono m)⟩
  let i : C(K,L) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨g,eg⟩ := ContinuousMap.exists_extension' isClosed_closedBall.isClosedEmbedding_subtypeVal f
  obtain ⟨a,ea⟩ := ContinuousMap.exists_extension'
    (f.continuous.isClosedEmbedding (j.mono m).injective) i
  have eq (z : L) (hz : z ∈ K) : g z = s z := congrFun eg ⟨z,hz⟩
  have b : K ∈ 𝓝 x := closedBall_mem_nhds _ p
  have d := image_nhds g.continuous a.continuous b fun z hz => by
    rw [eq z hz]
    exact congrFun ea ⟨z,hz⟩
  rw [eq x (mem_of_mem_nhds b)] at d
  exact mem_of_superset d (by rintro _ ⟨z,hz,rfl⟩; exact ⟨z,m hz,(eq z hz).symm⟩)

theorem image_chart {G : Type*} [TopologicalSpace G] (e : L ≃ₜ G)
    {f : L → G} {U : Set L} (n : U ∈ 𝓝 x) (h : ContinuousOn f U) (j : InjOn f U) :
    f '' U ∈ 𝓝 (f x) := by
  have t := domain n (e.symm.continuous.comp_continuousOn h)
    (e.symm.injective.injOn.comp j (mapsTo_univ _ _))
  refine mem_of_superset (e.symm.continuous.continuousAt.preimage_mem_nhds t) ?_
  rintro y ⟨z,hz,d⟩
  exact ⟨z,hz,e.symm.injective d⟩

end QINilpotent.PaperII.Section
