module

public import QINilpotent.PaperII.ShortAtom.Flux

/-! Directional moment selection on an analytic family. For a generic member choose a level with nonzero signed contribution. Almost every other member then gives the same level up to a null set. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E} {S : Type*} (l : S → (E →L[ℝ] ℝ))
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {v : S → V}

omit [FiniteDimensional ℝ L] [BorelSpace G] [IsHaarMeasure μ] [IsIsometricSMul G G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem representative {p : G → Prop} (d : Contributes μ e D F s)
    (u : MeasurableSet s) (q : ∀ᵐ y ∂μ, p y) : ∃ y ∈ s, p y := by
  obtain ⟨φ,w⟩ := d
  by_contra! r
  apply w
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae q,ae_restrict_mem u] with y t b using (r y b t).elim

include h a in
theorem track (w : Law H μ F s) (c : Contributes μ e D F s) (k : LipschitzWith K F)
    (b : ∀ x, ‖g x‖ ≤ C) (y : AnalyticOnNhd ℝ v univ)
    (d : Submodule.span ℝ (range v) = ⊤) (p : AnalyticOnNhd ℝ l univ)
    (t : ∀ z, ∀ᵐ x ∂μ, x ∈ s → l z (diff e i g x (H.cofactorField F (v z) x)) = 0) :
    ∃ U ⊆ s, Law H μ F U ∧ Contributes μ e D F U ∧
      ∃ r : E, ∀ x ∈ U, joint l (g x) r := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let ν : Measure S := addHaar
  have c₁ := continuousOn_univ.mp p.continuousOn
  obtain ⟨z,f⟩ := (generic_pairs (μ := μ) ν p a.continuous).exists
  obtain ⟨r,j⟩ := atom h c ((l z).continuous.comp a.continuous)
    (fun n => constants l n h a w k b y d c₁ t z)
  have m := h.measurable.inter
    (measurableSet_singleton r |>.preimage ((l z).continuous.comp a.continuous).measurable)
  obtain ⟨u,i,o⟩ := representative j m f
  let U := s ∩ {x | joint l (g x) (g u)}
  have ms : MeasurableSet U := by
    refine h.measurable.inter (IsClosed.measurableSet ?_)
    simp only [joint,ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq ((l z).continuous.comp a.continuous) continuous_const
  have e₁ : s ∩ (l z ∘ g) ⁻¹' {r} =ᵐ[μ] U := by
    filter_upwards [o] with x q
    change (x ∈ s ∧ l z (g x) = r) ↔ x ∈ s ∧ joint l (g x) (g u)
    rw [← show l z (g u) = r from i.2,q]
  refine ⟨U,inter_subset_left,?_,?_,g u,fun _ m => m.2⟩
  · apply flux_law h ν ms inter_subset_left (continuousOn_univ.mp y.continuousOn) d
    filter_upwards [generic (μ := μ) ν p a.continuous (continuous_const (y := g u))] with z q
    have e₂ : U =ᵐ[μ] s ∩ (l z ∘ g) ⁻¹' {l z (g u)} := by
      filter_upwards [q] with x j
      exact and_congr_right (fun _ => j.symm)
    apply flux_zero h ms inter_subset_left e₂
    refine Admissible.select H (H.cofactor_field μ h.lip _) h.measurable (w.free _)
      ((l z).lipschitzWith.locallyLipschitz.comp a) ?_ (measurableSet_singleton _)
    filter_upwards [t z,Admissible.chain H μ a (l z).differentiable] with x r k i
    rw [k,(l z).fderiv,LinearMap.comp_apply]
    exact r i
  · unfold Contributes at j ⊢
    rw [← Measure.restrict_congr_set e₁]
    exact j

end QINilpotent.PaperII.ShortDirectional
