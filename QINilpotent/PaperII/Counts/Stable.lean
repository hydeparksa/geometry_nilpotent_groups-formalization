module

public import QINilpotent.PaperII.Counts.Constant

/-! A value of the count at a target point is specified by its
integrals on sufficiently small compact sets. Such a value is
unique and persists throughout a neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G : Type*} [MetricSpace G]
    {F : G → G} {x y : G} {s U W K A B : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a d M : ℝ}

def Stable (μ : Measure G) (F : G → G) (r : G → ℝ) (U : Set G) (y : G) (a : ℝ) : Prop :=
  ∃ W ∈ 𝓝 y, ∀ ⦃K⦄, IsCompact K → K ⊆ W →
    (∫ x in F ⁻¹' K, U.indicator r x ∂μ) = a * μ.real K

omit [BorelSpace G] in
theorem Constant.stable (h : Constant μ F r U W a) (u : MeasurableSet U) (t : W ∈ 𝓝 y) :
    Stable μ F r U y a := by
  refine ⟨W,t,fun K k s => ?_⟩
  rw [integral_indicator u,restrict_restrict u,inter_comm]
  exact h.mass k s

omit [BorelSpace G] in
theorem Stable.near (h : Stable μ F r U y a) : ∀ᶠ z in 𝓝 y, Stable μ F r U z a := by
  obtain ⟨W,t,q⟩ := h
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr t)] with z u
  exact ⟨W,mem_interior_iff_mem_nhds.mp u,q⟩

omit [BorelSpace G] in
theorem Stable.unique [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
    [IsOpenPosMeasure μ] (h : Stable μ F r U y a) (h' : Stable μ F r U y d) : a = d := by
  obtain ⟨W,t,q⟩ := h
  obtain ⟨V,l,w⟩ := h'
  obtain ⟨K,k,m,s⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem t l))
  have p := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp m)).ne' k.measure_lt_top.ne
  exact mul_right_cancel₀ p.ne' ((q k (s.trans (interior_subset.trans inter_subset_left))).symm.trans
    (w k (s.trans (interior_subset.trans inter_subset_right))))

theorem Stable.empty (μ : Measure G) (r : G → ℝ) (u : Continuous F)
    (k : IsCompact (closure U)) (n : y ∉ F '' closure U) : Stable μ F r U y 0 := by
  refine ⟨_,(k.image u).isClosed.isOpen_compl.mem_nhds n,fun K a b => ?_⟩
  rw [zero_mul]
  refine Eq.trans (integral_congr_ae (g := fun _ => 0) ?_) (integral_zero _ _)
  filter_upwards [ae_restrict_mem (a.measurableSet.preimage u.measurable)] with x m
  exact indicator_of_notMem (fun t => b m ⟨x,subset_closure t,rfl⟩) _

variable {L : Type*} [Group G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

theorem Local.away (e : ExpChart G L) (h : Local μ F r) (u : Continuous F)
    (o : IsOpen U) (k : IsCompact (closure U)) (n : y ∉ F '' frontier U) :
    ∃ a : ℝ, Stable μ F r U y a := by
  have t := (k.of_isClosed_subset isClosed_frontier frontier_subset_closure).image u
  obtain ⟨W,w,yw,v⟩ := refine_domain e (t.isClosed.isOpen_compl.mem_nhds n)
  obtain ⟨b,_,c⟩ := domain w
  have z : Window F U W := ⟨o,k,b,c,fun _ m s => v (subset_closure s) (mem_image_of_mem F m)⟩
  obtain ⟨a,aW⟩ := h z
  exact ⟨a,aW.stable o.measurableSet (b.mem_nhds yw)⟩

end QINilpotent.PaperII.Counts
