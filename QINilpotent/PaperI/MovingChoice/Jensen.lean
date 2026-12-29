module

public import QINilpotent.PaperI.MovingChoice.Maximal
public import QINilpotent.PaperI.MovingChoice.Blend

/-! Splitting every point into a measurable pair cannot increase a maximal variance. Strict convexity forces equality. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.Decomposition
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open TopologicalSpace Metric

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (I : ι → C(X,ℝ))

def Mid (x y z : X) := ∀ i, I i x = (I i y + I i z)/2

variable {I} {σ : ProbabilityMeasure X} {y z : X → X}
    (hy : Measurable y) (hz : Measurable z)

omit [T2Space X] [SecondCountableTopology X]

theorem bounded_comp (σ : ProbabilityMeasure X) (f : C(X,ℝ)) (hy : Measurable y) :
    Integrable (fun x => f (y x)) (σ : Measure X) :=
  .of_bound (f.measurable.comp hy).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

noncomputable def halve (σ : ProbabilityMeasure X) (y z : X → X) :=
  blend (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (σ.map y) (σ.map z)

include hy hz

theorem halve_integral (σ : ProbabilityMeasure X) (f : C(X,ℝ)) :
    ∫ x, f x ∂(halve σ y z : Measure X) =
      ∫ x, (f (y x) + f (z x))/2 ∂(σ : Measure X) := by
  rw [halve,Blend.integral,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map hy.aemeasurable f.measurable.aestronglyMeasurable,
    integral_map hz.aemeasurable f.measurable.aestronglyMeasurable,
    integral_div,integral_add (bounded_comp σ f hy) (bounded_comp σ f hz)]
  ring

theorem jensen (max : MaximalVariance I σ) (h : ∀ x, Mid I x (y x) (z x)) (i : ι) :
    ∀ᵐ x ∂(σ : Measure X), I i (y x) = I i (z x) := by
  let f (i : ι) : C(X,ℝ) := ⟨fun x => (I i x)^2,(I i).continuous.pow 2⟩
  let g (i : ι) (x : X) := (f i (y x) + f i (z x))/2
  have hg (i : ι) : Integrable (g i) (σ : Measure X) :=
    ((bounded_comp σ (f i) hy).add (bounded_comp σ (f i) hz)).div_const _
  have hf (i : ι) : Integrable (f i) (σ : Measure X) := bounded_comp σ (f i) measurable_id
  have le (i : ι) : f i ≤ᵐ[(σ : Measure X)] g i := by
    refine ae_of_all _ fun x => ?_
    change (I i x)^2 ≤ ((I i (y x))^2 + (I i (z x))^2)/2
    rw [h x i]
    nlinarith [sq_nonneg (I i (y x) - I i (z x))]
  have e (i : ι) : square I (halve σ y z) i = ∫ x, g i x ∂(σ : Measure X) :=
    halve_integral hy hz σ (f i)
  have he := max (halve σ y z) (fun j => by
    rw [halve_integral hy hz σ (I j)]
    exact integral_congr_ae (ae_of_all _ fun x => h x j))
    (fun j => (integral_mono_ae (hf j) (hg j) (le j)).trans_eq (e j).symm) i
  rw [e] at he
  have hh := Motion.agree_of_integrals (hf i) (hg i) (le i)
    (le_antisymm (integral_mono_ae (hf i) (hg i) (le i)) he)
  filter_upwards [hh] with x hx
  change (I i x)^2 = ((I i (y x))^2 + (I i (z x))^2)/2 at hx
  rw [h x i] at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))

end QINilpotent.PaperI.Hull.Decomposition
