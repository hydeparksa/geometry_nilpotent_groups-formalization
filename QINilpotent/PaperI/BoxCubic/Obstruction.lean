module

public import QINilpotent.PaperI.BoxCubic.Flag

/-! Conclusion of the box contradiction once linearity and the high-weight cubic tests have been obtained. -/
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
variable {f M U Q}
variable {ρ : ℝ}
variable [Fintype ι]
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n}
variable [IsIsometricSMul G G]
variable {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (gap : Gap f d) (hs : σ ≤ d) (hk : κ ≤ 1/5) {u : G → V}

include hl q gap hs hk

theorem Record.Limits.obstruction (h : Record.Limits z l u)
    {B : V ≃ₗ[ℝ] V} (b : BlockIso f B) {A : V →ₗ[ℝ] V}
    (lin : ∀ x, u x = A (H.horizontal.p x)) (t : AboveTest f B A) : False := by
  have drop : Drops f A := by
    intro j s hs' le
    exact h.strict hl gap hs lin j hs' le
  exact h.not_upper hl gap hs lin q hk (t.upper b drop)

end QINilpotent.PaperI.Geometry
