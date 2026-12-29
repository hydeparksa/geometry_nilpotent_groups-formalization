module

public import QINilpotent.PaperII.AuditMetric.Tests

/-! Paper II, §1. A direct sum grading in an exponential chart, prior to choosing any metric or dilations on the group. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}

structure Layers (e : ExpChart G L) (i : V →ₗ[ℝ] L) (W : ℕ → Submodule ℝ L) (c : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ e.product
  injective : Function.Injective i
  start : W 0 = i.range
  step : ∀ j, W (j+1) = Submodule.span ℝ {z | ∃ v y, y ∈ W j ∧ e.ad (i v) y = z}
  total : ⨆ j, W j = ⊤
  direct : iSupIndep W
  stop : W c = ⊥

section
variable {N : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    {d : ExpChart N L}

theorem Layers.eq_stratum (h : Layers d i W c) : W = stratum d i := by
  funext j
  induction j with
  | zero => rw [stratum,h.start]
  | succ j ih => rw [stratum,h.step,ih]

end

namespace Layers
variable (h : Layers e i W c)
include h

theorem high {j : ℕ} (a : c ≤ j) : W j = ⊥ := by
  induction a with
  | refl => exact h.stop
  | step _ ih => simp [h.step,ih]

theorem ad {p q : ℕ} {x y : L} (a : x ∈ W p) (b : y ∈ W q) :
    e.ad x y ∈ W (p+q+1) := by
  let : MetricSpace G := e.exp.symm.isEmbedding.comapMetricSpace _
  rw [h.eq_stratum] at a b ⊢
  exact ad_stratum h.smooth a b

theorem induction {motive : L → Prop} (x : L)
    (mem : ∀ j y, y ∈ W j → motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  apply Submodule.iSup_induction W (motive := motive) _ mem zero add
  exact h.total.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ L))

theorem all [FiniteDimensional ℝ L] {S : Subgroup G} (b : ∀ v, e.exp (i v) ∈ S) : S = ⊤ := by
  have a (v : V) : i v ∈ e.directions S := by
    apply ExpChart.mem_directions
    intro t
    rw [← map_smul]
    exact b _
  apply ExpChart.top_of_directions h.smooth
  apply top_unique
  rw [← h.total]
  apply iSup_le
  intro j
  induction j with
  | zero => rw [h.start]; exact LinearMap.range_le_iff_comap.mpr (top_unique fun v _ => a v)
  | succ j ih =>
    rw [h.step]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,x,hx,rfl⟩
    exact ExpChart.ad_directions h.smooth (a v) (ih hx)

end Layers
end QINilpotent.PaperII.Audit
