module

public import QINilpotent.PaperI.KernelCubic.Boxes

/-! A single diagonal cubic. Use the product rule on the square times the
other coordinate. Thus the undifferentiated slow entries are always the
two regular ones. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {S : Action G (Hilbert μ)}
    {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {R : Powers.Potential S T} {B : Coefficients Ω U}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    (H : Stratified e δ i c)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (I : Letter e σ S X 1) (E : Equations R e X B)
    {t : ℝ} (ht : t < 1 / 2)
include H I E ht hν

theorem diagonal_cubic (x p : Dual ℝ U)
    (hx : Boxes μ σ t (fun g ω => x (R.f g ω)))
    (hp : Boxes μ σ 1 (fun g ω => p (R.f g ω))) :
    Paid e ν σ μ 1 (fun g ω => x (R.f g ω) *
      (x (R.f g ω) * p (B.v (R.P.shift g ω)) - x (B.v (R.P.shift g ω)) * p (R.f g ω))) := by
  let := hν
  let u := R.first.map x
  let v := R.first.map p
  let y := E.vary.map x
  let z := E.vary.map p
  have sq := product_varies u u
  have a := (times (times hx hx) hp).high (e := e) ν (ν.map e.exp.symm)
    (product_varies sq v) (d := 2) (by linarith)
  have f := product_derivative (product_derivative (E.diff.map x) (E.diff.map x)) (E.diff.map p)
  have g := product_varies sq z
  have k := (product_varies ((product_varies y u).add (product_varies u y)) v).add g
  have b := a.derivative (squareCosts μ) H X
  rw [observe_derivative ν σ (stratifiedLaw H) I _ k (f.scalar),
    show (2:ℝ)-1 = 1 by norm_num] at b
  have c := paid_boxes (e := e) (ν := ν) g
    (times (times hx hx) (E.speed_cost.map p)) (d' := 1) (by linarith)
  apply ((c.mul (3/2)).sub ((Paid.of_varies k b).mul (1/2))).congr
  intro g ω
  ring

theorem cubic [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    (hx : ∀ j, Boxes μ σ t (fun g ω => A.x j (R.f g ω)))
    (hp : Boxes μ σ 1 R.f) :
    Paid e ν σ μ 1 (fun g ω => T.T (R.f g ω) (R.f g ω) (B.v (R.P.shift g ω))) := by
  apply (Paid.all fun j => diagonal_cubic H ν hν I E ht (A.x j) (A.p j) (hx j)
    (hp.map (A.p j))).congr
  exact fun _ _ => (A.tensor _ _ _).symm

end Kernels

end QINilpotent.PaperI
