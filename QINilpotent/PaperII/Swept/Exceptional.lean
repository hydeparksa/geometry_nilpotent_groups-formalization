module

public import QINilpotent.PaperII.Swept.Volume

/-! The exceptional-set assertion for the mixed map.
Almost every translated line and level avoids all exceptional
source points simultaneously. -/
@[expose] public section
namespace QINilpotent.PaperII.Swept
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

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
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}

omit [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] in
theorem measurable (H : Stratified e D i c) (v : V)
    (u : Continuous F) (b : Continuous f) (k : IsCompact K) :
    MeasurableSet (tube H.horizontal v F f K) := by
  have t : Continuous (sweep H.horizontal v F f) := by
    refine Continuous.prodMk ((u.comp continuous_fst).mul ?_) (b.comp continuous_fst)
    exact e.exp.continuous.comp (i.continuous_of_finiteDimensional.comp
      (continuous_snd.smul continuous_const))
  obtain ⟨S,m,q⟩ := (isSigmaCompact_univ (X := ℝ))
  rw [tube,← q,prod_iUnion,image_iUnion]
  exact MeasurableSet.iUnion fun n => ((k.prod (m n)).image t).measurableSet

omit [FiniteDimensional ℝ V] in
theorem avoid (H : Stratified e D i c) (v : V)
    (u : LocallyLipschitz F) (b : LocallyLipschitz f) (k : IsCompact K)
    {p : G → Prop} (m : ∀ᵐ x ∂μ, x ∈ K → p x) :
    ∀ᵐ g ∂μ, ∀ᵐ t : ℝ, ∀ x ∈ K, ∀ s : ℝ, F x = path H.horizontal g v s → f x = t → p x := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  obtain ⟨_,u'⟩ := u.locallyLipschitzOn.exists_lipschitzOnWith_of_compact k
  obtain ⟨_,b'⟩ := b.locallyLipschitzOn.exists_lipschitzOnWith_of_compact k
  let N := {x | x ∈ K ∧ ¬p x}
  have s : N ⊆ K := fun _ h => h.1
  have n : μ N = 0 := by simpa [N,ae_iff] using m
  have a : ∀ᵐ z ∂μ.prod volume, z ∉ tube H.horizontal v F f N := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using
      null H.horizontal v (u'.mono s) (b'.mono s) n
  filter_upwards [ae_ae_of_ae_prod a] with g h
  filter_upwards [h] with t z x hx r e d
  exact of_not_not fun y => z (mem_tube.mpr ⟨x,⟨hx,y⟩,r,e,d⟩)

end QINilpotent.PaperII.Swept
