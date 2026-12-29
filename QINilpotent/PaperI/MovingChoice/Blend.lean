module

public import QINilpotent.PaperI.HullMeasure.Ergodic

/-! Convex combinations of probabilities and their first moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.Decomposition
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open TopologicalSpace Metric

variable {X : Type*} [MeasurableSpace X] {a b : ℝ}

noncomputable def blend (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (u v : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (u : Measure X) + ENNReal.ofReal b • (v : Measure X), by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add ha hb,h, ENNReal.ofReal_one]⟩

variable [TopologicalSpace X] [BorelSpace X]
namespace Blend

theorem integral [CompactSpace X] (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (u v : ProbabilityMeasure X) (f : C(X,ℝ)) :
    ∫ x, f x ∂(blend ha hb h u v : Measure X) =
      a * (∫ x, f x ∂(u : Measure X)) + b * ∫ x, f x ∂(v : Measure X) := by
  change ∫ x, f x ∂(ENNReal.ofReal a • (u : Measure X) + ENNReal.ofReal b • (v : Measure X)) = _
  have hf (w : ProbabilityMeasure X) : Integrable f (w : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure ((hf u).smul_measure ENNReal.ofReal_ne_top)
    ((hf v).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] (T : Motion G X)

theorem invariant (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) {u v : ProbabilityMeasure X}
    (hu : u ∈ T.laws ⊤) (hv : v ∈ T.laws ⊤) : blend ha hb h u v ∈ T.laws ⊤ := by
  rw [T.mem_laws]
  intro g hg
  have he : T.push g (blend ha hb h u v) =
      blend ha hb h (T.push g u) (T.push g v) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (T.act g)
        (ENNReal.ofReal a • (u : Measure X) + ENNReal.ofReal b • (v : Measure X)) =
      ENNReal.ofReal a • Measure.map (T.act g) u + ENNReal.ofReal b • Measure.map (T.act g) v
    rw [Measure.map_add _ _ (T.shift g).measurable,
      Measure.map_smul _ (T.shift g).measurable.aemeasurable,
      Measure.map_smul _ (T.shift g).measurable.aemeasurable]
  rw [he,(T.mem_laws _ _).mp hu g hg,(T.mem_laws _ _).mp hv g hg]

end Blend

end QINilpotent.PaperI.Hull.Decomposition
