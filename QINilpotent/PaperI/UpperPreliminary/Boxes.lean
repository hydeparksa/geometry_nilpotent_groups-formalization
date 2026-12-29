module

public import QINilpotent.PaperI.UpperPreliminary.Raise

/-! Uniform prices on the visible coordinates give a strict bound for both terms of the rebasing defect. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
include H sys raw list W

theorem Trial.measured :
    Loops.Measured σ sys.R A.coordinates (fun _ => W.v) := by
  rintro (k|k)
  · exact (of_price H v sys raw list ((W.regular k).raise W.uv) .clock).box
  exact (of_price H v sys raw list (W.passive k) .clock).box

theorem Trial.mark_cost (a : P.mixed = false) (small : W.v < 1)
    (x : U) (j : Axis ι κ Λ) :
    BoxCost (W.slope - scale δ q j) (sample σ (sys.R.row ((T.T x).flip (P.mark j)))) := by
  refine (W.measured H v sys raw list).row _ (fun _ hz => T.middle_zero hz _ _) ?_
  intro k ne
  cases j with
  | space j => rw [scale]; linarith [(W.space small).1]
  | clock => exact (ne (T.mem_common.mp (P.heat a).1 _ _)).elim
  | upper j => exact (ne (T.mem_common.mp (P.upper_mem j).1 _ _)).elim
  | lower j => exact (ne (T.mem_common.mp (P.lower_mem j) _ _)).elim

theorem Trial.defect (a : P.mixed = false) (small : W.v < 1) (x : U) :
    Returns.DefectCost σ S (sys.R.second x).field W.slope :=
  Loops.defect_cost H v list sys.marking (W.measured H v sys raw list) x
    (W.mark_cost H v sys raw list a small x) (fun _ _ _ => by linarith [(W.space small).1])

end QINilpotent.PaperI.Upper
