module

public import QINilpotent.PaperI.ExampleJets.Velocity

/-! The horizontal coordinates have speed at most one. A quadratic bound for the centre proves properness of the path metric. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

open Geometry Metric

theorem coords (v : V) : |v.1.1| ≤ ‖v‖ ∧ |v.1.2| ≤ ‖v‖ ∧ |v.2| ≤ ‖v‖ := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),le_max_right _ _⟩

theorem coord_polygon {g : H} {r : ℝ} (h : Polygon e LinearMap.id g r) :
    |g.x| ≤ r ∧ |g.y| ≤ r ∧ |g.z| ≤ r+r^2 := by
  induction h with
  | start => simp
  | @step g r w v ih =>
    obtain ⟨hx,hy,hz⟩ := coords v
    change |g.x+v.1.1| ≤ _ ∧ |g.y+v.1.2| ≤ _ ∧
      |g.z+(v.2-v.1.1*v.1.2/2)-g.y*v.1.1| ≤ _
    refine ⟨(abs_add_le _ _).trans (add_le_add ih.1 hx),
      (abs_add_le _ _).trans (add_le_add ih.2.1 hy),?_⟩
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul]
    have h1 := mul_le_mul ih.2.1 hx (abs_nonneg _) w.nonneg
    have h2 := mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
    have h3 := abs_sub v.2 (v.1.1*v.1.2/2)
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
    nlinarith [ih.2.2,mul_nonneg w.nonneg (norm_nonneg v)]

theorem horizontal (g : H) : |g.x| ≤ length e g ∧ |g.y| ≤ length e g :=
  ⟨(le_length e).mpr fun _ h => (coord_polygon h).1,
   (le_length e).mpr fun _ h => (coord_polygon h).2.1⟩

theorem central_bound {g : H} {r : ℝ} (hr : 1 ≤ r) (h : length e g ≤ r) :
    |g.z| ≤ 6*r^2 := by
  obtain ⟨s,w,hs⟩ : ∃ s, Polygon e LinearMap.id g s ∧ s < r+1 := by
    obtain ⟨s,w,hs⟩ := exists_lt_of_csInf_lt ⟨_,reach e g⟩ (show length e g < r+1 by linarith)
    exact ⟨s,w,hs⟩
  nlinarith [(coord_polygon w).2.2,w.nonneg]

theorem proper (r : ℝ) : IsCompact {g | length e g ≤ r} := by
  let s := max 1 r
  have hs : 1 ≤ s := le_max_left _ _
  refine ((isCompact_closedBall (0 : V) (6*s^2)).image H.chart.symm.continuous).of_isClosed_subset
    (isClosed_le (continuous_length e smooth) continuous_const) ?_
  intro g h
  have hg := le_trans (show length e g ≤ r from h) (le_max_right 1 _)
  have he : length e g ≤ 6*s^2 := hg.trans (by nlinarith)
  refine ⟨H.coord g,mem_closedBall_zero_iff.mpr ?_,rfl⟩
  simp only [Prod.norm_def,H.coord,Equiv.coe_fn_mk,Real.norm_eq_abs,max_le_iff]
  exact ⟨⟨(horizontal g).1.trans he,(horizontal g).2.trans he⟩,central_bound hs hg⟩


end QINilpotent.PaperI.Examples.Heis
