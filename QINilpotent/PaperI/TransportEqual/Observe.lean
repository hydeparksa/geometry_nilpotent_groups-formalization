module

public import QINilpotent.PaperI.TransportEqual.Boxes
public import QINilpotent.PaperI.TransportEqual.Eliminate
public import QINilpotent.PaperI.PowerMeasured.Source

/-! The equal-length equation on an arbitrary section. At height zero the area replacement and the stationary transfer take the place of the strict length bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} [Fintype α] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : α → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (bounds : ListBounds T e (fun j => i (v j)) (fun _ => 1) f s b)
    (red : Reduced T) (le : s ≤ b) {r : ℝ} (hr : 0 ≤ r) (lt : s+b < 1+r)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include H list bounds red le hr lt hν

theorem equal_observe (j : α) (x : U) :
    High (Square μ) (ν.map e.exp.symm)
      (Ordered.letter H v j (observe ν σ e (1+r) (sys.R.second x)) -
        atHeight r (sys.R.source e ν σ ((T.T x).flip (m j)))) := by
  let z := Module.finBasis ℝ U
  have pair := split_below z red le lt x
  have m' := bounds.boxes H v sys list z
  have box := bounds.full H v sys list (fun _ => le_rfl)
  have I := list.letter sys.R.strong sys.R.P j
  rw [sys.R.at_source]
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [add_zero] at pair ⊢
    obtain ⟨_,_,t⟩ := list.shrinks H v
    have q := Loops.second_replacement I (sys.equations j) x m' box zero_le_one
      zero_lt_one t (stratifiedLaw H) hν pair
    rw [sys.marks] at q
    exact q.high
  have q := Loops.second_above I (sys.equations j) x m' box zero_le_one
    zero_lt_one ν (ν.map e.exp.symm) (stratifiedLaw H)
    (show (1:ℝ) < 1+r by linarith) pair
  rw [sys.marks,add_sub_cancel_left] at q
  exact q

theorem equal_equation {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Representatives T E) :
    ∃ K, Equation H v (ν.map e.exp.symm) P m K
      ((heightMap e μ r).comp (sys.R.source e ν σ)) :=
  equation_of_basis (fun x => observe ν σ e (1+r) (sys.R.second (P.s x)))
    (fun j x => equal_observe H v sys list bounds red le hr lt hν j (P.s x))

end QINilpotent.PaperI.Transport
