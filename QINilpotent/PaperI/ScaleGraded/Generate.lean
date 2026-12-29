module

public import QINilpotent.PaperI.ScaleGraded.Homogeneous

/-! Symbols of degree one generate. The corresponding conjugates already span the entire vector space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem span_step {N : ℕ → Submodule ℝ L} (first : ∀ x, P.pr 0 x ∈ N 0)
    (step : ∀ i x y, y ∈ N i → P.chart.ad (P.pr 0 x) y ∈ N (i+1)) (i : ℕ) {y : L}
    (hy : y ∈ series C i) : P.pr i y ∈ N i := by
  induction i generalizing y with
  | zero => exact first _
  | succ i ih =>
    rw [series_succ] at hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x,y,h,rfl⟩ := ha
      have hh := step i x _ (ih h)
      rwa [P.ad_symbol (show x ∈ series C 0 from Submodule.mem_top) h,zero_add] at hh
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul a b _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem generate {N : Submodule ℝ L} (first : ∀ x, P.pr 0 x ∈ N)
    (step : ∀ x y, y ∈ N → P.chart.ad (P.pr 0 x) y ∈ N) : N = ⊤ := by
  apply top_unique
  intro x _
  rw [← P.sum x]
  apply Submodule.sum_mem
  intro i _
  simpa only [pr_pr] using P.span_step (N := fun _ => N) first (fun _ => step) i (P.pr_mem i x)

inductive Axis : L → Prop
  | first (x : L) : Axis (P.pr 0 x)
  | move (x : L) {y : L} : Axis y → Axis (P.chart.Ad (P.chart.exp (P.pr 0 x)) y)

theorem axes : Submodule.span ℝ {y | P.Axis y} = ⊤ := by
  let N := Submodule.span ℝ {y | P.Axis y}
  have move (x : L) {y : L} (hy : y ∈ N) : P.chart.Ad (P.chart.exp (P.pr 0 x)) y ∈ N := by
    induction hy using Submodule.span_induction with
    | mem a h => exact Submodule.subset_span (Axis.move x h)
    | zero => rw [map_zero]; exact N.zero_mem
    | add a b _ _ h k => rw [map_add]; exact N.add_mem h k
    | smul r a _ h => rw [map_smul]; exact N.smul_mem _ h
  apply P.generate fun x => Submodule.subset_span (Axis.first x)
  intro x y hy
  apply N.isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp (ExpChart.ad_deriv_apply P.smooth (P.pr 0 x) y))
  apply Eventually.of_forall
  intro s
  rw [zero_add,zero_smul,P.chart.zero,P.chart.Ad_one,← map_smul]
  exact N.smul_mem _ (N.sub_mem (move _ hy) hy)

end Split

end QINilpotent.PaperI.Scaling
