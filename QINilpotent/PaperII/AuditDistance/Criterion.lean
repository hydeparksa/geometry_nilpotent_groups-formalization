module

public import QINilpotent.PaperII.AuditDistance.Metric
public import QINilpotent.PaperII.AuditCharts.Statements

/-! Eliminate metric assumptions from either proof in the exponential-coordinate model. The equivalence applies to the actual input grading. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

def rigid (e : ExpChart G L) (i : V →ₗ[ℝ] L) (W : ℕ → Submodule ℝ L) : Prop :=
  ∀ F : G → G, bilipschitz e i F → ∃ A : L ≃ₗ[ℝ] L,
    (∀ x y, A (e.ad x y) = e.ad (A x) (A y)) ∧ (∀ j, (W j).map A.toLinearMap = W j) ∧
    ∀ x, F (e.exp x) = F 1 * e.exp (A x)

theorem criterion : let _ := h.metric; rigid e i W ↔ globalAffinity h.dilations := by
  let _ := h.metric
  have := h.isometric
  rw [← global_iff h.stratified]
  unfold rigid global chartAffine
  rw [← h.eq_stratum]

theorem first_iff : let _ := h.metric; h.stratified.tensor.first = ⊥ ↔
    ∀ x : V, (∀ z ∈ W 1, e.ad (i x) z = 0) → x = 0 := by
  let _ := h.metric
  have a (v : V) : v ∈ h.stratified.tensor.first ↔ ∀ z ∈ W 1, e.ad (i v) z = 0 := by
    rw [Triple.mem_first,congrFun h.eq_stratum 1]
    constructor
    · intro k z hz
      rw [stratum] at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u,b,m,rfl⟩ := hy
        obtain ⟨w,rfl⟩ : b ∈ i.range := m
        exact k u w
      | zero => exact map_zero _
      | add _ _ _ _ l n => rw [map_add,l,n,add_zero]
      | smul _ _ _ l => rw [map_smul,l,smul_zero]
    exact fun k u w => k _ (mem_next_stratum u (mem_first_stratum e i w))
  constructor
  · intro s x b
    exact (Submodule.mem_bot ℝ).mp (s ▸ (a x).mpr b)
  exact fun s => bot_unique fun x hx => s _ ((a x).mp hx)

end QINilpotent.PaperII.Audit.Layers
