module

public import QINilpotent.PaperI.BoxRecords.Top

/-! Paper I §8, equation (records). Failure of the bound produces a sequence of first crossings. -/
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
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q} [Fintype ι] (q : Box f U Q)

include q in
theorem Box.records [IsIsometricSMul G G] (models : M.models f H K) (hk : 0 ≤ K)
    (gap : Gap f d) (hs : 0 < σ) (hd : σ ≤ d) (fail : ¬ BoxGain f M U Q κ σ) :
    ∃ C : ℝ, 0 < C ∧ Nonempty (∀ n : ℕ, Record f M U Q κ σ C n) := by
  obtain ⟨C,hC,h⟩ := Family.fixed U q.compact models hk gap q.basis
  have hc : FixedBound f M U Q d C := h
  exact ⟨C,hC,⟨fun n => (hc.record hC hs hd fail n).some⟩⟩

end QINilpotent.PaperI.Geometry
