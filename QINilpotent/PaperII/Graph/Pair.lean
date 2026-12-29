module

public import QINilpotent.PaperII.Graph.Equation

/-! A projected pair from different summands has rank at
most one. Only the fact that both summands cannot be sent to the
same non-zero summand is needed here. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    {ι : Type*} {R : ι → Submodule ℝ V} {j d a b : ι}

noncomputable def pairMap (v w : V) : ℝ × ℝ →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

omit [FiniteDimensional ℝ V] in
theorem pair_apply (v w : V) (z : ℝ × ℝ) : pairMap v w z = z.1 • v + z.2 • w := rfl

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem pair_flat (law : smoothLaw e) (h : e.ad (i v) (i w) = 0) : Flat e i (pairMap v w) := by
  intro s t
  have g : e.ad (i w) (i v) = 0 := by rw [ExpChart.ad_skew law,h,neg_zero]
  simp [pair_apply,h,g,ExpChart.ad_self law]

structure Projection (R : ι → Submodule ℝ V) (d : ι) (J : V →L[ℝ] V) : Prop where
  fix : ∀ v ∈ R d, J v = v
  kill : ∀ j, j ≠ d → ∀ v ∈ R j, J v = 0

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Projection.off {P : Horizontal e D V} (q : Projection R d J) (r : Decomposition P R)
    {g : V ≃ₗ[ℝ] V} (hg : g ∈ fullGroup P) (hv : v ∈ R j)
    (n : (R j).map g.toLinearMap ≠ R d) : J (g v) = 0 := by
  obtain ⟨z,hz⟩ := r.perm j _ hg
  exact q.kill z (fun t => n (hz.trans (congrArg R t))) _ (hz ▸
    (show g v ∈ (R j).map g.toLinearMap from ⟨v,hv,rfl⟩))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Projection.thin {P : Horizontal e D V} (q : Projection R d J) (r : Decomposition P R)
    (hv : v ∈ R a) (hw : w ∈ R b) (ne : a ≠ b) : Thin P J (pairMap v w) := by
  intro g hg
  have z : J (g v) = 0 ∨ J (g w) = 0 := by
    by_cases h : (R a).map g.toLinearMap = R d
    · by_cases k : (R b).map g.toLinearMap = R d
      · have m : g v ∈ (R b).map g.toLinearMap := by
          rw [k,← h]; exact ⟨v,hv,rfl⟩
        obtain ⟨u,hu,eq⟩ := m
        have f := Submodule.disjoint_def.mp (r.ind.pairwiseDisjoint ne) v hv
          (show v ∈ R b from (g.injective eq) ▸ hu)
        left; rw [f,map_zero,map_zero]
      exact Or.inr (q.off r hg hw k)
    exact Or.inl (q.off r hg hv h)
  rcases z with z|z
  · exact ⟨J (g w),fun t => by
      simp only [pair_apply,map_add,map_smul,z,smul_zero,zero_add]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
  exact ⟨J (g v),fun t => by
    simp only [pair_apply,map_add,map_smul,z,smul_zero,add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩

end QINilpotent.PaperII.Graph
