module

public import QINilpotent.PaperII.ShortArea.Pieces

/-! The sum of patch integrals is absolutely convergent for every integrable signed source weight, including all normalised derivatives. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
namespace Pieces
variable {G : Type*} [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {F : G → G} {r b : G → ℝ} {s : Set G}
    (P : Pieces μ F r s b)

omit [Group G] [BorelSpace G] in
theorem pairwise : Pairwise (Function.onFun Disjoint (fun i : P.parts => i.val)) :=
  P.disjoint.on_injective Subtype.val_injective fun i => i.property

theorem norm_sum (cf : Continuous F) (v : Measurable b)
    (t : IntegrableOn (fun x => b x * r x) s μ) :
    Summable fun i : P.parts => ∫ y, ‖(P.patch i).weight b y‖ ∂μ := by
  let : Countable P.parts := P.countable.to_subtype
  have w := t.mono_set (iUnion_subset P.subset)
  have m (i) := (P.patch i).compact.measurableSet
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun i => (P.patch i).norm cf v (P.bounded i).choose_spec)
    (hasSum_integral_iUnion m P.pairwise w.norm).summable

include P in
theorem integral (D : Dilations G) (l : LocallyLipschitz F)
    (k : IsCompact (closure s)) (v : Measurable b)
    (t : IntegrableOn (fun x => b x * r x) s μ)
    [SecondCountableTopology G] [IsHaarMeasure μ] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] :
    Integrable (total F s (fun x => b x * sign (r x))) μ ∧
      (∫ x in s, b x * r x ∂μ) = ∫ y, total F s (fun x => b x * sign (r x)) y ∂μ := by
  let : Countable P.parts := P.countable.to_subtype
  have e : s =ᵐ[μ] ⋃ i : P.parts, i.val := by
    filter_upwards [P.cover] with x p
    exact ⟨fun z => mem_iUnion.mpr (p z),fun z => iUnion_subset P.subset z⟩
  have w := t.mono_set (iUnion_subset P.subset)
  have m (i) := (P.patch i).compact.measurableSet
  have z := P.norm_sum l.continuous v t
  have a (i) := (P.patch i).integrable l.continuous v (P.bounded i).choose_spec
  have eq := (Area.avoid D l k P.cover).mono fun _ d =>
    (on_fibre P.patch P.subset P.pairwise d b).symm
  refine ⟨(Area.series (fun i => (P.patch i).measurable l.continuous v) a z).congr eq,?_⟩
  rw [setIntegral_congr_set e,integral_iUnion m P.pairwise w,
    ← integral_congr_ae eq,← integral_tsum_of_summable_integral_norm a z]
  exact tsum_congr fun i => ((P.patch i).integral l.continuous v (P.bounded i).choose_spec).symm

end Pieces

end QINilpotent.PaperII.Short
