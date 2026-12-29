module

public import QINilpotent.PaperI.UpperPreliminary.Rough
public import QINilpotent.PaperI.UpperPreliminary.Boxes

/-! Differentiating the preliminary estimate on a short arm isolates the second coordinate. The corrected section removes its linear error. -/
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
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [SFinite ν] [FiniteDimensional ℝ U]
include H sys raw list W hν
local notation "∂₀" => letter H v
local notation "M₀" => observe ν σ e d sys.R.third
local notation "read₀" => sys.R.source e ν σ
local notation "Good₀" => High (Square μ) (ν.map e.exp.symm)

theorem Trial.second_high (small : W.v < 1) (low : d ≤ 2+W.u) (j : ι) :
    Good₀ (observe ν σ e W.slope (sys.R.second (A.e j))) := by
  let := hν
  let k : Axis ι κ Λ := .space (some j)
  let I := list.letter sys.R.strong sys.R.P k
  let r := W.slope+1
  have room := (W.space small).1
  have le : d ≤ r := by unfold r; linarith [W.uv]
  have hk : scale δ q k = 1 := rfl
  have eq : r - scale δ q k = W.slope := by rw [hk]; unfold r; ring
  have hi : (sys.B k).i = A.e j := sys.marks k
  have err : Paid e ν σ μ (r-scale δ q k) (sys.R.error (sys.B k)) := by
    refine (W.error H v sys raw list hν k le (W.shorter k (by simp [k]) |>.trans_le le)).congr ?_
    intro g ω
    rw [show P.mark k = A.e j from rfl,P.skew,P.clean,neg_zero,sub_zero]
  have quad := Loops.paid_quadratic (e := e) (ν := ν) (W.measured H v sys raw list) (sys.B k).i
    (u := W.v + W.v) (fun _ _ _ => le_rfl) (show W.v+W.v < r-scale δ q k by rw [eq]; linarith)
  have he := Loops.marked_equation I (sys.equations k) (stratifiedLaw H) err quad
  rw [hi,eq] at he
  have hd := (W.preliminary H v sys raw list hν small low).derivative (squareCosts μ) H (i (v k))
  simpa only [r,add_sub_cancel_left] using he.sub (squareCosts μ) hd

end QINilpotent.PaperI.Upper
