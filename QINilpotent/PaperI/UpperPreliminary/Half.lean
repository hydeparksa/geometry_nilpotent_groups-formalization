module

public import QINilpotent.PaperI.UpperPreliminary.Boxes

/-! The old order of the second potential is at most two with arbitrary loss. Only the short letters have non-zero readings modulo the common kernel. -/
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
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
include H sys raw list W

theorem Trial.half (a : P.mixed = false) (small : W.v < 1)
    (x : U) {b : ℝ} (hb : 2 < b) :
    Loops.HalfArms σ e (fun j => i (v j)) b (sys.R.second x).field := by
  intro j
  let I := list.letter sys.R.strong sys.R.P j
  have ha := list.positive j
  have lt := (W.len j).2.trans_lt hb
  have hf := Boxes.of_rows sys.R.first (by norm_num : (0:ℝ) ≤ 2) (W.old H v sys raw list)
  have hk := Loops.unmarked_cost (sys.equations j) I (W.measured H v sys raw list) x
    (fun _ _ _ => by linarith : ∀ k l, T.T x (A.coordinates.e k) (A.coordinates.e l) ≠ 0 →
      W.v + W.v ≤ b) hf (by norm_num) ha lt
  have hm := W.mark_cost H v sys raw list a small x j
  refine Loops.second_half I (sys.equations j) x hk (mul_div_cancel₀ _ ha.ne').le
    (b := (b-scale δ q j)/scale δ q j) ?_ ?_
  · rw [sys.marks]
    exact Loops.ray_of_box I hm ha (div_nonneg (sub_nonneg.mpr lt.le) ha.le)
      (by rw [mul_div_cancel₀ _ ha.ne']; linarith [(W.space small).2])
  rw [mul_add,mul_one,mul_div_cancel₀ _ ha.ne']
  linarith

theorem Trial.old_second (a : P.mixed = false) (small : W.v < 1)
    (x : U) {b : ℝ} (hb : 2 < b) :
    BoxCost b (sample σ (sys.R.second x).field) :=
  Loops.old_bound sys.R.P (Loops.second_one sys.R x) (W.defect H v sys raw list a small x)
    ((W.space small).2.trans hb).le H v (W.half H v sys raw list a small x hb)

end QINilpotent.PaperI.Upper
