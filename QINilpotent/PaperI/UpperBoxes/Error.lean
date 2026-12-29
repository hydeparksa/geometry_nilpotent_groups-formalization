module

public import QINilpotent.PaperI.UpperBoxes.Cubic

/-! On ordinary letters only the alternating linear marking remains in the error. The same estimate at a higher height will start the drift argument. -/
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

theorem Trial.error {z : ℝ} (j : Axis ι κ Λ) (le : d ≤ z)
    (lt : scale δ q j + W.u < z) :
    Paid e ν σ μ (z-scale δ q j)
      (fun g ω => sys.R.error (sys.B j) g ω - τ (sys.R.f g ω) (P.mark j)) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have E := sys.equations j
  have I := list.letter sys.R.strong sys.R.P j
  have law := stratifiedLaw H
  have u := W.pos
  have ar := (W.area H v sys raw list hν j).higher (show d-scale δ q j ≤ z-scale δ q j by linarith)
  have fixed := sys.R.shift_paid sh law hν E.fixed (show 0 ≤ z-scale δ q j by linarith)
  have lower := lower_sum (ν := ν) (e := e) A E (s := W.u)
    (fun k => (of_price H v sys raw list (W.regular k) j).box)
    (show W.u < z-scale δ q j by linarith)
  have cub := Upper.cubic H I E hν (list.positive j) u.le (u.le.trans W.uv) lt
    (W.cubic.trans_le le) A (fun k => of_price H v sys raw list (W.regular k) j)
    (fun k => of_price H v sys raw list (W.passive k) j)
  refine Loops.paid_congr (((fixed.add lower).add (ar.mul (1/2))).add (cub.mul (1/3))) ?_
  intro g
  filter_upwards [(sys.R.P.mp g).quasiMeasurePreserving.ae (linear_expansion A (sys.terms j))]
    with ω hω
  simp only [Potential.error,hω,sys.marks]
  ring

theorem Trial.remainder (j : Axis ι κ Λ) (hj : j ≠ .clock) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (d-scale δ q j) (sys.equations j).error -
       atHeight (d-scale δ q j) (sys.R.source e ν σ (τ.flip (P.mark j)))) :=
  Loops.paid_sub _ _ (W.error H v sys raw list hν j le_rfl (W.shorter j hj))

end QINilpotent.PaperI.Upper
