module

public import QINilpotent.PaperI.HessianMoment.Ordered
public import QINilpotent.Common.OpenChart
public import QINilpotent.PaperI.AreaProducts.Regular

/-! Continuity at the identity on a ray is part of the strong moment derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem ray_limit {f : ℝ → Ω → M} {x : Ω → M} (h : Rate μ f (fun _ => 0) x) :
    MomentLimit μ (𝓝 0) f 0 := by
  have t : MomentLimit μ (𝓝[≠] (0 : ℝ)) (fun t _ => t) 0 :=
    .deterministic nhdsWithin_le_nhds
  have hp : MomentLimit μ (𝓝[≠] (0:ℝ)) f 0 := by
    apply (Approaches.left_small t h.quot).congr
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    exact Eventually.of_forall fun _ => by simp only [sub_zero,smul_inv_smul₀ ne]
  rw [← pure_sup_nhdsNE (0:ℝ)]
  apply MomentLimit.zero_iff.mpr
  refine ⟨eventually_sup.mpr ⟨?_,hp.mem⟩,fun p he ht =>
    tendsto_sup.mpr ⟨?_,(MomentLimit.zero_iff.mp hp).2 p he ht⟩⟩
  · exact eventually_pure.mpr (h.base.congr h.start.symm)
  · have eq : lpNorm (f 0) p μ = 0 := by rw [lp_ae _ h.start,lp_const he,norm_zero]
    simpa only [eq] using tendsto_pure_nhds (fun i => lpNorm (f i) p μ) 0

omit [NormedSpace ℝ M] in
theorem limit_zero {J : Type*} {l : Filter J} {f : J → Ω → M}
    (h : MomentLimit μ l f 0) : Approaches μ l f (fun _ => 0) :=
  ⟨.const _,by simpa only [sub_zero] using h⟩

end QINilpotent.PaperI.Powers
