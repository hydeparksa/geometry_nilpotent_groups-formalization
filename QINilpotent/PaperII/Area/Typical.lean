module

public import QINilpotent.PaperII.Area.Series

/-! Almost every target point avoids the image of the exceptional
set. On a compact source set every remaining preimage is isolated,
so these fibres are finite. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K A : Set G} {r : G → ℝ} {M : ℝ}

theorem avoid (D : Dilations G) (l : LocallyLipschitz F)
    (k : IsCompact (closure A)) {p : G → Prop}
    (h : ∀ᵐ x ∂μ, x ∈ A → p x) :
    ∀ᵐ y ∂μ, ∀ x ∈ A, F x = y → p x := by
  obtain ⟨_,u⟩ := l.locallyLipschitzOn.exists_lipschitzOnWith_of_compact k
  let N := {x | x ∈ A ∧ ¬ p x}
  have n : μ N = 0 := by simpa [N,ae_iff] using h
  have a := lipschitzOn_null D μ (u.mono (show N ⊆ closure A from
    fun _ m => subset_closure m.1)) n
  have v : ∀ᵐ y ∂μ, y ∉ F '' N := by simpa [ae_iff] using! a
  filter_upwards [v] with y hy x hx t
  exact by_contra fun b => hy ⟨x,⟨hx,b⟩,t⟩

theorem finite (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (k : IsCompact (closure A)) :
    ∀ᵐ y ∂μ, (preimages F A y).Finite := by
  have z := avoid D l (A := closure A) (by rwa [closure_closure]) (p := lowerAt F)
    (((H.ae_pansu μ l).and j).mono (fun x h _ => red_center l h.1 h.2))
  filter_upwards [z] with y h
  refine Set.Finite.subset (Jumps.compact_discrete (y := y) k l.continuous ?_)
    (inter_subset_inter_left _ subset_closure)
  intro x m b
  obtain ⟨p,q⟩ := Fibres.cover e l.continuous (h x m b)
  filter_upwards [p.property.2.source.mem_nhds q.source] with z hz eq
  exact unique q hz eq

end QINilpotent.PaperII.Area
