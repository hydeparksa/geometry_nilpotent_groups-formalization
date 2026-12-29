module

public import QINilpotent.PaperI.SpatialFourth.Pull

/-! Uniform isometry extends strong continuity from indicators. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
namespace Spatial
variable (T : Spatial S)
variable [IsProbabilityMeasure μ] [TopologicalSpace G] (strong : S.Strong)

omit [IsProbabilityMeasure μ] in
theorem continuous_closed :
    IsClosed {x : Fourth μ | Continuous fun g => T.pull g x} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  have hc : Continuous (fun g => T.pull g y) := hy
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto g) (ε/3) (by positivity)] with k hk
  have hh := dist_triangle4 (T.pull k x) (T.pull k y) (T.pull g y) (T.pull g x)
  rw [dist_pull,dist_pull,dist_comm y x] at hh
  linarith

omit [IsProbabilityMeasure μ] in
theorem continuous_of_all (h : ∀ x : Fourth μ, HasMoments μ ⇑x → Continuous (fun g => T.pull g x))
    (x : Fourth μ) : Continuous (fun g => T.pull g x) := by
  apply Lp.induction (by norm_num) (fun x => Continuous (fun g => T.pull g x)) _ _ T.continuous_closed x
  · intro c s hs hμ
    apply h
    rw [Lp.simpleFunc.coe_indicatorConst]
    intro p _
    exact (memLp_congr_ae indicatorConstLp_coeFn).mpr
      (memLp_indicator_const p hs.nullMeasurableSet c (Or.inr hμ.ne))
  · intro _ _ _ _ _ hf hg
    simp only [map_add]
    exact hf.add hg

end Spatial

end QINilpotent.PaperI.Scaling
