module

public import QINilpotent.PaperI.PowerExpansion.Budget

/-! The paired term in the interior and the cubic term in the differentiated error, for any scalar reading of the tensor. -/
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

include hν in
theorem Measured.area (l : Dual ℝ Z) (j k : ι) :
    let R := (M.sys l).R
    let B := (M.sys l).B k
    Paid e ν σ μ (3 - a j - a k) (fun g ω =>
      (M.scalar l).T (R.f g ω) (B.v (R.P.shift g ω)) (x j)) := by
  intro R B
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  let I := list.letter R.strong R.P k
  let E := (M.sys l).equations k
  have b (n r : α) := Paid.active (e := e) (ν := ν) (σ := σ) (μ := μ)
    (d := 3 - a j - a k) l (t.T (A.vector n) (A.vector r) (x j))
    (fun h => (fit.bound H v list (M.sys l) n k).area I E sh (stratifiedLaw H) hν
      (fit.bound H v list (M.sys l) r k) (list.positive k) (by linarith [le j,le k])
      (A.area n r j h))
  refine (Paid.all fun n => Paid.all (b n)).congr fun g ω => ?_
  rw [M.eval]
  exact A.pair_formula _ _ _ _

omit [ν.IsInvInvariant] [BorelSpace L] in
theorem Measured.cubic (l : Dual ℝ Z) (j : ι) :
    let R := (M.sys l).R
    let B := (M.sys l).B j
    Paid e ν σ μ (3 - a j) (fun g ω =>
      (M.scalar l).T (R.f g ω) (R.f g ω) (B.v (R.P.shift g ω))) := by
  intro R B
  let I := list.letter R.strong R.P j
  let E := (M.sys l).equations j
  have b (n r k : α) := Paid.active (e := e) (ν := ν) (σ := σ) (μ := μ)
    (d := 3 - a j) l (t.T (A.vector n) (A.vector r) (A.vector k))
    (fun h => (fit.bound H v list (M.sys l) n j).cubic I E ν (stratifiedLaw H)
      (fit.bound H v list (M.sys l) r j) (fit.bound H v list (M.sys l) k j)
      (list.positive j) (by linarith [le j]) (A.length n j) (A.length r j) (A.cubic n r k h))
  refine (Paid.all fun n => Paid.all fun r => Paid.all (b n r)).congr fun g ω => ?_
  rw [M.eval]
  exact A.cubic_formula _ _ _ _

end QINilpotent.PaperI.Powers
