module

public import QINilpotent.PaperII.Area.Conclusion

/-! Admissibility for the completed Haar measure. Modifying the domain on a
null set changes almost no fibres over a relatively compact window. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {s t : Set G}

structure AdmissibleSet (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G) :
    Prop where
  lip : LocallyLipschitz F
  measurable : NullMeasurableSet s μ
  free : ∀ v, divFree μ e i (s.indicator (H.cofactorField F v))

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem free_iff (z : t =ᵐ[μ] s) (Y : G → V) :
    divFree μ e i (t.indicator Y) ↔ divFree μ e i (s.indicator Y) := by
  have p : t.indicator Y =ᵐ[μ] s.indicator Y := indicator_ae_eq_of_ae_eq_set z
  unfold divFree
  refine forall_congr' fun φ => ?_
  apply Eq.to_iff
  congr 1
  apply integral_congr_ae
  filter_upwards [p] with x h
  rw [h]

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem AdmissibleSet.representative (a : AdmissibleSet H μ F s) :
    ∃ t ⊆ s, t =ᵐ[μ] s ∧ Law H μ F t := by
  obtain ⟨t,h,m,z⟩ := a.measurable.exists_measurable_subset_ae_eq
  exact ⟨t,h,z,a.lip,m,fun v => (free_iff z _).mpr (a.free v)⟩

open Area

theorem divergence (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : NullMeasurableSet s μ)
    (h : LocallyConstantCounts μ F (signed e D F) s) : AdmissibleSet H μ F s := by
  obtain ⟨t,_,mt,z⟩ := m.exists_measurable_subset_ae_eq
  have b : LocallyConstantCounts μ F (signed e D F) t := by
    intro U o k
    obtain ⟨n,c,w⟩ := h o k
    refine ⟨n,c,?_⟩
    have a := Area.avoid D l k (p := fun x => x ∈ t ↔ x ∈ s)
      (z.mono fun _ hx _ => hx)
    filter_upwards [w,a] with y q r hy
    refine Eq.trans ?_ (q hy)
    have eq : preimages F (t ∩ U) y = preimages F (s ∩ U) y := by
      ext x
      exact ⟨fun ⟨⟨b,d⟩,e⟩ => ⟨⟨(r x d e).mp b,d⟩,e⟩,
        fun ⟨⟨b,d⟩,e⟩ => ⟨⟨(r x d e).mpr b,d⟩,e⟩⟩
    unfold Area.count Area.total
    rw [eq]
  have p := flux_div H l j mt b
  exact ⟨l,m,fun v => (free_iff z _).mp (p.free v)⟩

end QINilpotent.PaperII.Audit
