module

public import QINilpotent.PaperII.ShortArea.Finite

/-! Signed change of variables on the regular part for all measurable real weights with integrable signed product. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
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
    {s W U : Set G} {a : ℝ}
    {K₀ : Set G} {r b : G → ℝ}

include H in
theorem finite_regular (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (k : IsCompact (closure s)) :
    ∀ᵐ y ∂μ, (preimages F s y).Finite := by
  obtain ⟨P⟩ := pieces (H := H) l j m (measurable_const (a := (1:ℝ)))
  exact P.finite D l k ((signed_local H μ l).integrableOn_isCompact k |>.mono_set subset_closure)

include H in
theorem real_weight (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (k : IsCompact (closure s))
    (v : AEStronglyMeasurable b μ) (t : IntegrableOn (fun x => b x * signed e D F x) s μ) :
    Integrable (total F s (fun x => b x * sign (signed e D F x))) μ ∧
      (∫ x in s, b x * signed e D F x ∂μ) =
      ∫ y, total F s (fun x => b x * sign (signed e D F x)) y ∂μ := by
  obtain ⟨P⟩ := pieces (H := H) l j m v.measurable_mk
  have eq : (fun x => b x * signed e D F x) =ᵐ[μ.restrict s]
      (fun x => v.mk b x * signed e D F x) := by
    filter_upwards [ae_restrict_of_ae v.ae_eq_mk] with x hx
    rw [hx]
  have z : total F s (fun x => v.mk b x * sign (signed e D F x)) =ᵐ[μ]
      total F s (fun x => b x * sign (signed e D F x)) := by
    have q := Area.avoid D l k (p := fun x => b x = v.mk b x)
      (v.ae_eq_mk.mono fun _ hx _ => hx)
    filter_upwards [q] with y hy
    refine tsum_congr fun x => ?_
    dsimp only
    rw [hy _ x.property.1 x.property.2]
  obtain ⟨a,u⟩ := P.integral D l k v.measurable_mk (t.congr eq)
  exact ⟨a.congr z,(integral_congr_ae eq).trans <| u.trans (integral_congr_ae z)⟩

end QINilpotent.PaperII.Short
