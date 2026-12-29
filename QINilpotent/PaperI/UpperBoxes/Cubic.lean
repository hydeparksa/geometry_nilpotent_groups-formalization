module

public import QINilpotent.PaperI.UpperBoxes.Area

/-! Integration by parts in a single diagonal cubic. Only the regular reading needs a strict margin after adding one letter length. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {X : L} {a d : ℝ} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} (H : Stratified e Δ i c)
    (I : Letter e σ S X a) (E : Equations R e X B)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
     [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {s r : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (hr : 0 ≤ r) (le : a+s < d) (lt : s+s+r < d)
include H I E hν ha hs hr le lt

open Kernels

theorem cubic_row {x p : Dual ℝ U} (hx : RowBound R e σ X a x s) (hp : RowBound R e σ X a p r) :
    Paid e ν σ μ (d-a) (fun g ω => x (R.f g ω) *
      (x (R.f g ω) * p (B.v (R.P.shift g ω)) - x (B.v (R.P.shift g ω)) * p (R.f g ω))) := by
  let := hν
  let u := R.first.map x
  let v := R.first.map p
  let y := E.vary.map x
  let z := E.vary.map p
  have sq := product_varies u u
  have ux := scalar_boxes u hs hx.box
  have vp := scalar_boxes v hr hp.box
  have A := (times (times ux ux) vp).high (e := e) ν (ν.map e.exp.symm)
    (product_varies sq v) lt
  have f := product_derivative (product_derivative (E.diff.map x) (E.diff.map x)) (E.diff.map p)
  have k := (product_varies ((product_varies y u).add (product_varies u y)) v).add
    (product_varies sq z)
  have b := A.derivative (squareCosts μ) H X
  rw [observe_derivative ν σ (stratifiedLaw H) I _ k (f.scalar)] at b
  have g := hx.cubic I E ν (stratifiedLaw H) hx hp ha (by linarith : a < d)
    (by linarith) (by linarith) lt
  apply ((g.mul (3/2)).sub ((Paid.of_varies k b).mul (1/2))).congr
  intro g ω
  ring

theorem cubic [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    (hx : ∀ j, RowBound R e σ X a (A.x j) s)
    (hp : ∀ j, RowBound R e σ X a (A.p j) r) :
    Paid e ν σ μ (d-a) (fun g ω => T.T (R.f g ω) (R.f g ω) (B.v (R.P.shift g ω))) :=
  (Paid.all fun j => cubic_row H I E hν ha hs hr le lt (hx j) (hp j)).congr
    fun _ _ => (A.tensor _ _ _).symm

end QINilpotent.PaperI.Upper
