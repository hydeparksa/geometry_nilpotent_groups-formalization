module

public import QINilpotent.PaperII.AuditLength.Reverse

/-! The length infimum is a genuine metric with the original topology.
The lower and upper estimates ensure separation and finite reachability. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]

include H

theorem connected (x y : G) : (costs e i x y).Nonempty := by
  obtain ⟨_,_,p⟩ := upper H
  obtain ⟨d,a,_⟩ := p x y
  exact ⟨d,a⟩

omit H [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsTopologicalGroup G]
    [IsIsometricSMul G G] in
theorem le_cost {x y : G} {d : ℝ} (h : d ∈ costs e i x y) :
    horizontalDist e i x y ≤ d :=
  csInf_le ⟨0,fun _ => costs_nonneg⟩ h

theorem self (x : G) : horizontalDist e i x x = 0 :=
  (le_cost (self_cost _ _ _)).antisymm (le_csInf (connected H x x) fun _ => costs_nonneg)

theorem triangle (x y z : G) :
    horizontalDist e i x z ≤ horizontalDist e i x y + horizontalDist e i y z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (connected H x y)
  intro p h
  rw [sub_le_iff_le_add,add_comm]
  apply sub_le_iff_le_add.mp
  apply le_csInf (connected H y z)
  intro q k
  rw [sub_le_iff_le_add,add_comm]
  exact le_cost (join h k)

theorem separates (x y : G) (h : horizontalDist e i x y = 0) : x = y := by
  obtain ⟨_,_,b⟩ := comparison H
  exact dist_le_zero.mp (by simpa [h] using (b x y).1)

theorem opens (s : Set G) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, horizontalDist e i x y < ε → y ∈ s := by
  obtain ⟨C,c,d⟩ := comparison H
  rw [Metric.isOpen_iff]
  constructor
  · intro l x m
    obtain ⟨r,p,k⟩ := l x m
    refine ⟨r/C,by positivity,fun y h => k ?_⟩
    rw [mem_ball,dist_comm]
    exact (d x y).1.trans_lt ((lt_div_iff₀' c).mp h)
  intro l x m
  obtain ⟨r,p,k⟩ := l x m
  refine ⟨r/C,by positivity,fun y h => k y ?_⟩
  rw [mem_ball,dist_comm] at h
  exact (d x y).2.trans_lt ((lt_div_iff₀' c).mp h)

@[instance_reducible] noncomputable def metric (H : Stratified e D i c) : MetricSpace G :=
  MetricSpace.ofDistTopology (horizontalDist e i) (self H) (same _ _) (triangle H) (opens H)
    (separates H)

end QINilpotent.PaperII.Audit.Length
