module

public import QINilpotent.PaperI.NetRange.Weights

/-! The ordinary dilation preserves all cubic relations. For the weighted dilation use just one total weight at a time. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} {δ : G →* G} (cont : Continuous δ)
    (act : ∀ v, δ (H.horizontal.lift v) = H.horizontal.lift (stretch f r t v))
variable {q₃ : L →ₗ[ℝ] Z} {w v : List V} {y : L}

omit [FiniteDimensional ℝ V]

theorem scale_relator (hr : 0 < r) (hw : wordPoint H w = e.exp y)
    (hy : y ∈ relators e i q₃) :
    e.exp.symm (wordPoint H (w.map (fun x => r • x))) ∈ relators e i q₃ := by
  rw [word_scale H hr,hw,← D.linear_exp e hr,H.weight hy.1 hr,e.exp.symm_apply_apply]
  exact (relators e i q₃).smul_mem _ hy

include cont act in
theorem stretch_relator (hr : 0 < r) (ht : 0 < t) (hw : wordPoint H w = e.exp y)
    (hy : y ∈ relators e i q₃) (sum : t = 1 ∨ ∃ s, y ∈ cubics H f s) :
    e.exp.symm (wordPoint H (w.map (stretch f r t))) ∈ relators e i q₃ := by
  rcases sum with rfl | ⟨s,h⟩
  · rw [show (⇑(stretch f r 1)) = (fun x => r • x) from funext (stretch_one f)]
    exact scale_relator H hr hw hy
  rw [stretch_point H f act,hw,← e.exp_logHom e δ cont,e.exp.symm_apply_apply,
    stretch_cubics H f cont act ht h]
  exact (relators e i q₃).smul_mem _ hy

end QINilpotent.PaperI.Geometry
