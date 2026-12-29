module

public import QINilpotent.PaperI.PowerExpansion.Error

/-! Paper I §9, the ordered equation eq:joint from the scalar power budget. The weak derivative is taken after estimating the full error. -/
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

include raw
variable [Fintype κ] [FiniteDimensional ℝ U]

theorem Measured.ordered (b : Basis κ ℝ U) (l : Dual ℝ Z) (j k : ι) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D (stratifiedLaw H) (i (v k))
        (Estimates.D (stratifiedLaw H) (i (v j))
          (observe ν σ e 3 (M.sys l).R.third)) +
        atHeight (3 - a j - a k) (M.source ν σ (slot t x l j k))) := by
  let := hν
  let Y := M.sys l
  let I := list.letter Y.R.strong Y.R.P
  have E := M.error H v list hν fit le raw b l j
  have B := M.interior H v list hν fit le l j k
  rw [hessian ν σ (stratifiedLaw H) (I j) (I k) (Y.equations j) (Y.equations k),
    M.observe_row ν σ l,add_right_comm]
  exact B.add (squareCosts μ) (E.derivative (squareCosts μ) H _)

omit list fit le [SFinite ν] in
theorem Measured.joint (b : Basis κ ℝ U) (c₀ : Basis τ ℝ Z) {θ : ℝ}
    (list₀ : Letters σ e (fun j => i (v j)) (fun j => travel θ (w j)))
    {B : Expansion t x (fun j => travel θ (w j)) α}
    (bound : B.Fits e (fun j => i (v j)) u) (len : ∀ j, travel θ (w j) ≤ 3/2) :
    Joint c₀ H v (ν.map e.exp.symm) θ (M.source ν σ) (M.centres ν σ c₀) t x w := by
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  exact fun j k y => M.ordered H v list₀ hν bound len raw b (c₀.coord y) j k

end QINilpotent.PaperI.Powers
