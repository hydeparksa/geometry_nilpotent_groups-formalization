module

public import QINilpotent.PaperII.Fibres.Basis
public import QINilpotent.PaperII.Fibres.Pullback

/-! Source and target neighbourhoods with disjoint boundary data.
At each regular point one such pair also controls all other points
in the source neighbourhood by their distances from the centre. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G} {n : ℕ}

structure Window (F : G → G) (U W : Set G) : Prop where
  source : IsOpen U
  compact : IsCompact (closure U)
  target : IsOpen W
  connected : IsConnected W
  avoids : ∀ y ∈ frontier U, F y ∉ W

structure Fits (F : G → G) (U W : Set G) (x : G) : Prop where
  source : x ∈ U
  target : F x ∈ W
  controls : ∃ C : ℝ, ∀ y ∈ U, dist y x ≤ C * dist (F y) (F x)

noncomputable def pairs (e : ExpChart G L) (F : G → G) : Set (Set G × Set G) :=
  {p ∈ domains e ×ˢ domains e | Window F p.1 p.2}

theorem pairs_countable (e : ExpChart G L) (F : G → G) : (pairs e F).Countable :=
  ((domains_countable e).prod (domains_countable e)).mono fun _ m => m.1

theorem cover (e : ExpChart G L) (cf : Continuous F) (h : lowerAt F x) :
    ∃ p : pairs e F, Fits F p.val.1 p.val.2 x := by
  obtain ⟨b,r,hb,hr,a⟩ := h
  obtain ⟨U,u,xu,ku⟩ := refine_domain e (ball_mem_nhds x hr)
  obtain ⟨o,cp,_⟩ := domain u
  have t : IsCompact (F '' frontier U) :=
    (cp.of_isClosed_subset isClosed_frontier frontier_subset_closure).image cf
  have n : F x ∉ F '' frontier U := by
    rintro ⟨y,m,d⟩
    rw [o.frontier_eq] at m
    have q := a y (mem_ball.mp (ku m.1))
    rw [d,dist_self] at q
    have w : y = x := dist_le_zero.mp (nonpos_of_mul_nonpos_right q hb)
    exact m.2 (w.symm ▸ xu)
  obtain ⟨W,w,yw,v⟩ := refine_domain e (t.isClosed.isOpen_compl.mem_nhds n)
  have z : Window F U W := ⟨o,cp,(domain w).1,(domain w).2.2,fun y m s =>
    v (subset_closure s) (mem_image_of_mem F m)⟩
  refine ⟨⟨(U,W),⟨u,w⟩,z⟩,xu,yw,b⁻¹,fun y m => ?_⟩
  rw [le_inv_mul_iff₀ hb]
  exact a y (mem_ball.mp (ku (subset_closure m)))

end QINilpotent.PaperII.Fibres
