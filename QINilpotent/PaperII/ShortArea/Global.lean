module

public import QINilpotent.PaperII.ShortArea.Complex
public import QINilpotent.PaperII.ShortRank.Regular

/-! Global version of short:push. Properness supplies relatively compact preimages. Fibres and exceptional sets are controlled by a countable exhaustion. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
open Complex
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
    {b' : G → ℂ}

structure AreaMap (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G) : Prop where
  lip : LocallyLipschitz F
  growth : ProperGrowth F
  measurable : MeasurableSet s
  regular : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0

namespace AreaMap

variable (h : AreaMap H μ F s)
include h

theorem finite : ∀ᵐ y ∂μ, (preimages F s y).Finite := by
  let K (n : ℕ) := F ⁻¹' closedBall 1 (n:ℝ)
  have f (n : ℕ) : ∀ᵐ y ∂μ, (preimages F (s ∩ K n) y).Finite := by
    have cp : IsCompact (K n) := h.growth.compact D h.lip.continuous (compact_ball_one D _)
    exact finite_regular (H := H) h.lip (h.regular.mono fun _ a b => a b.1)
      (h.measurable.inter cp.measurableSet)
      (cp.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right cp.isClosed))
  filter_upwards [ae_all_iff.mpr f] with y hy
  obtain ⟨n,t⟩ := exists_nat_ge (dist y 1)
  exact (hy n).subset fun x hx => ⟨⟨hx.1,mem_closedBall.mpr <|
    (show F x = y from hx.2).symm ▸ t⟩,hx.2⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem avoid {p : G → Prop} (n : ∀ᵐ x ∂μ, x ∈ s → p x) :
    ∀ᵐ y ∂μ, ∀ x ∈ s, F x = y → p x := by
  have a (k : ℕ) : ∀ᵐ y ∂μ, ∀ x ∈ closedBall 1 (k:ℝ), F x = y → x ∈ s → p x :=
    Area.avoid D h.lip (by rw [isClosed_closedBall.closure_eq];exact compact_ball_one D _)
      (n.mono fun _ z _ => z)
  filter_upwards [ae_all_iff.mpr a] with y hy x hx t
  obtain ⟨k,m⟩ := exists_nat_ge (dist x 1)
  exact hy k _ (mem_closedBall.mpr m) t hx

omit h [IsTopologicalGroup G] [IsIsometricSMul G G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ L] in
theorem indicator (K : Set G) :
    fibreSum e D F (s ∩ F ⁻¹' K) b' = K.indicator (fibreSum e D F s b') := by
  funext y
  by_cases m : y ∈ K
  · have eq : preimages F (s ∩ F ⁻¹' K) y = preimages F s y :=
      Subset.antisymm (inter_subset_inter_left _ inter_subset_left) fun x hx =>
        ⟨⟨hx.1,show F x ∈ K from (show F x = y from hx.2).symm ▸ m⟩,hx.2⟩
    rw [Set.indicator_of_mem m,fibreSum,fibreSum,Area.total,Area.total,eq]
  rw [Set.indicator_of_notMem m]
  have : IsEmpty (preimages F (s ∩ F ⁻¹' K) y) := ⟨fun x =>
    m ((show F x.val = y from x.property.2) ▸ (show F x.val ∈ K from x.property.1.2))⟩
  exact tsum_empty

theorem on_compact (cp : IsCompact K₀) (m : AEStronglyMeasurable b' μ)
    (t : IntegrableOn (fun x => signed e D F x • b' x) (s ∩ F ⁻¹' K₀) μ) :
    IntegrableOn (fibreSum e D F s b') K₀ μ ∧
      (∫ x in s ∩ F ⁻¹' K₀, signed e D F x • b' x ∂μ) =
      ∫ y in K₀, fibreSum e D F s b' y ∂μ := by
  have k := h.growth.compact D h.lip.continuous cp
  have a := complex_weight (H := H) (s := s ∩ F ⁻¹' K₀) h.lip (h.regular.mono fun _ a b => a b.1)
    (h.measurable.inter k.measurableSet)
    (k.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right k.isClosed)) m t
  rwa [indicator,integrable_indicator_iff cp.measurableSet,integral_indicator cp.measurableSet] at a

end AreaMap

end QINilpotent.PaperII.Short
