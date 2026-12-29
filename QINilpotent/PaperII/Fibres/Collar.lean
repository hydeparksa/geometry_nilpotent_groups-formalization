module

public import QINilpotent.PaperII.Fibres.Recovery

/-! The pullback of a target test multiplied by a locally Lipschitz
function can be cut off sharply along the source domain. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G} {n : ℕ}

omit [Group G] in
theorem inside {g : G → ℝ} (o : IsOpen U) (m : x ∈ U) :
    U.indicator g =ᶠ[𝓝 x] g :=
  eventually_of_mem (o.mem_nhds m) fun _ hx => indicator_of_mem hx _

omit [FiniteDimensional ℝ L] in
theorem Window.outside (w : Window F U W) (cf : Continuous F)
    (φ : Test e W) (g : G → ℝ) (m : x ∉ U) :
    x ∉ tsupport (U.indicator (fun y => g y * φ.val (F y))) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  by_cases a : x ∈ closure U
  · have b : x ∈ frontier U := w.source.frontier_eq.symm ▸ (show x ∈ closure U \ U from ⟨a,m⟩)
    have z := notMem_tsupport_iff_eventuallyEq.mp (show F x ∉ tsupport φ.val from
      fun t => w.avoids x b (test_support φ t))
    filter_upwards [z.comp_tendsto (cf.tendsto x)] with y h
    by_cases q : y ∈ U <;> simp [q,show φ.val (F y) = 0 from h]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds a] with y h
  exact indicator_of_notMem (show y ∉ U from fun t => h (subset_closure t)) _

omit [FiniteDimensional ℝ L] in
theorem Window.cut (w : Window F U W) (φ : Test e W)
    (l : LocallyLipschitz φ.val) (hf : LocallyLipschitz F)
    {g : G → ℝ} (hg : LocallyLipschitz g) :
    let a := U.indicator fun x => g x * φ.val (F x)
    LocallyLipschitz a ∧ HasCompactSupport a := by
  intro a
  refine ⟨fun x => ?_,w.compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono support_indicator_subset)⟩
  by_cases hx : x ∈ U
  · obtain ⟨k,s,t,b⟩ := mul_local hg (l.comp hf) x
    refine ⟨k,U ∩ s,inter_mem (w.source.mem_nhds hx) t,?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    dsimp [a]
    rw [indicator_of_mem hy.1,indicator_of_mem hz.1]
    exact b.dist_le_mul y hy.2 z hz.2
  have t : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (w.outside hf.continuous φ g hx)
  refine ⟨0,{y | a y = 0},t,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simp [show a y = 0 from hy,show a z = 0 from hz]

end QINilpotent.PaperII.Fibres
