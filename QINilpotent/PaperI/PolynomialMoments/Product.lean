module

public import QINilpotent.PaperI.PolynomialMoments.Fields

/-! Polynomial moment bounds for products and linear images. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : Ω → E} {h : Ω → F} {p : ℝ≥0∞}
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
namespace PolyMoments

theorem clm (a : PolyMoments μ f) (A : E →L[ℝ] F) :
    PolyMoments μ (fun ω => A (f ω)) :=
  ⟨a.all.clm A,(a.cost.scale (norm_nonneg A)).mono fun _ _ ht => lp_clm a.all A ht⟩

theorem linear [FiniteDimensional ℝ E] (a : PolyMoments μ f) (A : E →ₗ[ℝ] F) :
    PolyMoments μ (fun ω => A (f ω)) := a.clm A.toContinuousLinearMap

theorem neg (a : PolyMoments μ f) : PolyMoments μ (fun ω => -f ω) :=
  a.clm (-ContinuousLinearMap.id ℝ E)

theorem pair (a : PolyMoments μ f) (b : PolyMoments μ h) :
    PolyMoments μ (fun ω => (f ω,h ω)) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using (a.clm (ContinuousLinearMap.inl ℝ E F)).add
      (b.clm (ContinuousLinearMap.inr ℝ E F))

theorem smul {u : Ω → ℝ} (a : PolyMoments μ u) (b : PolyMoments μ f) :
    PolyMoments μ (fun ω => u ω • f ω) :=
  ⟨a.all.smul b.all,((a.cost.mul b.cost (fun _ => lpNorm_nonneg)).double).mono
    fun _ _ ht => lp_smul a.all b.all ht⟩

theorem poly [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    (a : PolyMoments μ f) {A : E → F} (h : PolynomialMap A) :
    PolyMoments μ (fun ω => A (f ω)) := by
  induction h with
  | const v => exact .const _
  | add _ _ h k => exact h.add k
  | factor v _ h => exact (a.linear v).smul h

end PolyMoments

end QINilpotent.PaperI.Scaling
