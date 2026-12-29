module

public import QINilpotent.PaperI.PowerExpansion.Active

/-! Bounds for the two errors in the ordered Hessian. The affine argument takes place at height three halves on the full first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    {α : Type*} [Fintype α]
    (M : Measured S e (fun j => i (v j)) x t u)
    (list : Letters σ e (fun j => i (v j)) a) (A : Expansion t x a α)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant] [SFinite ν]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {A} (fit : A.Fits e (fun j => i (v j)) u) (le : ∀ j, a j ≤ 3/2)
include H list fit le
variable (raw : RawRows e (fun j => i (v j)) u)
include hν

include raw in
theorem Measured.error [Fintype κ] (b : Basis κ ℝ U) (l : Dual ℝ Z) (j : ι) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (3 - a j) ((M.sys l).equations j).error) := by
  let Y := M.sys l
  have box (p : Dual ℝ U) : BoxCost (3/2) (sample σ (Y.R.row p)) :=
    Y.row_box H v list p fun r => ⟨1,by rw [mul_one]; exact le r, raw p r⟩
  have h := Y.linear_paid H v hν list (by norm_num) le box b j
  have a₀ := h.higher (show (3:ℝ)/2 ≤ 3 - a j by linarith [le j])
  have b₀ := M.cubic H v list (ν := ν) fit le l j
  apply Paid.observe_high _ ((M.sys l).equations j).error
  apply (a₀.add (b₀.mul (1/3))).congr
  intro g ω
  simp only [Potential.error,Y]
  ring

theorem Measured.interior (l : Dual ℝ Z) (j k : ι) :
    let Y := M.sys l
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (3 - a j - a k) ((Y.equations k).interior (Y.B j).i) +
      observe ν σ e (3 - a j - a k) (Y.R.first.map (slot t x l j k))) := by
  intro Y
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have h := M.area H v list hν fit le l j k
  have b := Y.R.shift_paid sh (stratifiedLaw H) hν ((Y.equations k).lower (x j))
    (show 0 ≤ 3 - a j - a k by linarith [le j,le k])
  let p := (Y.equations k).interior (Y.B j).i
  let q := Y.R.first.map (slot t x l j k)
  rw [← observe_add ν σ e _ p q (p.add q) (fun _ => ae_eq_refl _)]
  apply Paid.observe_high
  apply (h.sub b).congr
  intro g ω
  simp only [Potential.interior,Y,(M.sys l).marks,M.eval,slot,LinearMap.comp_apply,
    LinearMap.flip_apply]
  ring

end QINilpotent.PaperI.Powers
