module

public import QINilpotent.PaperI.MovingLaw.Sequence

/-! Every limit law of the moving smooth averages is invariant under the entire source group. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsMulRightInvariant μ]

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω]
    (T : Hull.Motion G Ω) (ρ : W.G →* G) (χ : Mollifier W.e μ)

variable {W μ T ρ χ} {R : ℕ → ℝ} {ω : ℕ → Ω} {ν : ProbabilityMeasure Ω}
    (hc : Continuous ρ) (hr : Tendsto R atTop atTop) (pos : ∀ i, 0 < R i)
    (lim : Tendsto (fun i => orbitLaw W μ T ρ χ (R i) (ω i)) atTop (𝓝 ν))

omit [IsMulRightInvariant μ] [T2Space Ω] [SecondCountableTopology Ω] in
include hc pos lim in
theorem test_limit (f : C(Ω,ℝ)) :
    Tendsto (fun i => test μ χ.test (fun y => f (T.act (ρ (W.D.δ (R i) y)) (ω i))))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure Ω))) := by
  simp_rw [← orbitLaw_apply W μ T χ hc (pos _)]
  exact (ProbabilityMeasure.continuous_integral_of_compactSpace f).continuousAt.tendsto.comp lim

include hc hr pos lim in
theorem invariant_limit (onto : Function.Surjective ρ) : T.Invariant ν := by
  intro g
  obtain ⟨x,rfl⟩ := onto g
  apply (T.mem_stabilizer ν _).mp
  change T.push (ρ x) ν = ν
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let F : C(Ω,ℝ) := f.toContinuousMap.comp ⟨_,T.shift (ρ x)⟩
  let u (i : ℕ) (y : W.G) := f (T.act (ρ (W.D.δ (R i) y)) (ω i))
  have cu (i : ℕ) : Continuous (u i) :=
    f.continuous.comp ((T.orbit _).comp (hc.comp (W.D.continuous (pos _))))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have zero := test_translate μ χ.test (contracts (W := W) hr pos x) cu
    (M := B) (fun _ _ => hB _ (mem_univ _))
  have eq (i : ℕ) (y : W.G) : u i (y * (W.D.δ (R i)).symm x) =
      F (T.act (ρ (W.D.δ (R i) y)) (ω i)) := by
    unfold u
    rw [map_mul,MulEquiv.apply_symm_apply,map_mul,T.mul]
    rfl
  simp_rw [eq] at zero
  rw [Hull.Motion.push,ProbabilityMeasure.toMeasure_map,
    integral_map (T.shift _).aemeasurable (show AEStronglyMeasurable (⇑f) _ from
      f.continuous.aestronglyMeasurable)]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((test_limit hc pos lim F).sub (test_limit hc pos lim f.toContinuousMap)) zero)

end QINilpotent.PaperI.Moving
