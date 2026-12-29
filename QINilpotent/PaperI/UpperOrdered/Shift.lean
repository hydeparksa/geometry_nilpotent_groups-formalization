module

public import QINilpotent.PaperI.UpperBoxes.Error

/-! The derivative of the retained first row is a stationary field, including in the critical case of zero remaining height. -/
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

omit raw W [FiniteDimensional ℝ U] in
theorem shifted_row (j : Axis ι κ Λ) (l : Dual ℝ U) (le : scale δ q j ≤ s) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v j (atHeight s (sys.R.source e ν σ l))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have E := sys.equations j
  have I := list.letter sys.R.strong sys.R.P j
  have pay := sys.R.shift_paid sh (stratifiedLaw H) hν (E.velocity l) (sub_nonneg.mpr le)
  rw [letter,sys.R.at_source,
    observe_derivative ν σ (stratifiedLaw H) I _ (E.vary.map l) (E.df l)]
  exact pay.observe_high _

theorem Trial.error_derivative (j : Option ι) (k : Axis ι κ Λ) (le : scale δ q k ≤ d-1) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v k (observe ν σ e (d-1) (sys.equations (.space j)).error)) := by
  let cost := squareCosts μ
  have a := (W.remainder H v sys raw list hν (.space j) (by simp)).derivative cost H (i (v k))
  rw [map_sub,scale] at a
  have b := shifted_row H v sys list hν k (τ.flip (P.mark (.space j))) le
  have E := a.add cost b
  rw [sub_add_cancel] at E
  exact E

end QINilpotent.PaperI.Upper
