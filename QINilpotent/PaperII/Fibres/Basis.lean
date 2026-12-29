module

public import QINilpotent.PaperII.Cofactor.Centre

/-! A countable basis of relatively compact connected chart domains,
with room to take a closure inside a prescribed neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G} {n : ℕ}

open TopologicalSpace

noncomputable def domains (e : ExpChart G L) : Set (Set G) :=
  range fun j : ℕ × ℕ => e.exp.symm ⁻¹' ball (denseSeq L j.1) (1 / (j.2 + 1 : ℝ))

theorem domains_countable (e : ExpChart G L) : (domains e).Countable := countable_range _

theorem domain (h : U ∈ domains e) : IsOpen U ∧ IsCompact (closure U) ∧ IsConnected U := by
  obtain ⟨⟨j,n⟩,rfl⟩ := h
  refine ⟨isOpen_ball.preimage e.exp.symm.continuous,?_,
    e.exp.symm.isConnected_preimage.mpr ((convex_ball _ _).isConnected
      ⟨denseSeq L j,mem_ball_self (by dsimp; positivity)⟩)⟩
  rw [← e.exp.symm.preimage_closure]
  exact e.exp.symm.isCompact_preimage.mpr
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)

theorem refine_domain (e : ExpChart G L) (h : U ∈ 𝓝 x) :
    ∃ B ∈ domains e, x ∈ B ∧ closure B ⊆ U := by
  have t : e.exp ⁻¹' U ∈ 𝓝 (e.exp.symm x) :=
    e.exp.continuous.continuousAt.preimage_mem_nhds (by simpa using h)
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨n,d⟩ := exists_nat_one_div_lt (half_pos p)
  obtain ⟨j,a⟩ := (denseRange_denseSeq L).exists_dist_lt (e.exp.symm x)
    (show (0:ℝ) < 1 / (n + 1 : ℝ) by positivity)
  refine ⟨_,⟨(j,n),rfl⟩,a,?_⟩
  rw [← e.exp.symm.preimage_closure]
  intro y m
  have w := mem_closedBall.mp (closure_ball_subset_closedBall (mem_preimage.mp m))
  have v : e.exp.symm y ∈ ball (e.exp.symm x) r := by
    refine mem_ball.mpr ((dist_triangle_right _ _ (denseSeq L j)).trans_lt ?_)
    dsimp at w
    linarith
  simpa only [mem_preimage,e.exp.apply_symm_apply] using b v

end QINilpotent.PaperII.Fibres
