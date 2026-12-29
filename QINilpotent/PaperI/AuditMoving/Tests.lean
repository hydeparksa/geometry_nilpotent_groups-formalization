module

public import QINilpotent.PaperI.AuditMoving.Graded

/-! Use an arbitrary mass-one test for the moving law. Symmetry is needed only for a separate, inner mollifier. -/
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
    (T : Hull.Motion G Ω) (ρ : W.G →* G) (χ : Kernel W.e)

def TestLimit (R : ℕ → ℝ) (ω : ℕ → Ω) (ν : ProbabilityMeasure Ω) :=
  ∀ f : C(Ω,ℝ), Tendsto (fun i => test μ χ (fun y => f (T.act (ρ (W.D.δ (R i) y)) (ω i))))
    atTop (𝓝 (∫ x, f x ∂(ν : Measure Ω)))

variable {W μ T ρ χ} {R : ℕ → ℝ} {ω : ℕ → Ω} {ν : ProbabilityMeasure Ω}
    (hc : Continuous ρ) (hr : Tendsto R atTop atTop) (pos : ∀ i, 0 < R i)
    (lim : TestLimit W μ T ρ χ R ω ν)


include hc hr pos lim in
theorem TestLimit.invariant (onto : Function.Surjective ρ) : T.Invariant ν := by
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
  have zero := test_translate μ χ (contracts (W := W) hr pos x) cu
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
    ((lim F).sub (lim f.toContinuousMap)) zero)

end QINilpotent.PaperI.Moving
