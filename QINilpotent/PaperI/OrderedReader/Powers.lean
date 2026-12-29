module

public import QINilpotent.PaperI.OrderedRay.Return

/-! The two pure squares and then the first derivative on the reading
arm. In particular we need no mixed principal equations on this list. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {κ : Type*} [Fintype κ] (b : Coordinates T κ) {p : κ → ℝ}
    (list : Letters σ e (fun j => i (v j)) a)
    (fit : ∀ k j, RayPower e (fun g r => size r (u (b.r k) g)) (i (v j)) (p k / a j))

include H list fit

variable [FiniteDimensional ℝ U] {d : ℝ} (le : ∀ j, a j ≤ d)
    (x : U) (active : ∀ k l, T.T x (b.e k) (b.e l) ≠ 0 → p k + p l < d)
    (pure : ∀ j, High (Square μ) (ν.map e.exp.symm)
      (letter H v j (atHeight (d-a j) (sys.R.source e ν σ (slot T x (m j))))))
include hν le active pure

theorem pure_squares : High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e d (sys.R.second x)) := by
  let := hν
  apply High.of_powers H (squareCosts μ) v
  intro j
  refine ⟨2,?_⟩
  have E := (first H v sys hν b list fit j x (le j) active).derivative (squareCosts μ) H (i (v j))
  rw [map_sub] at E
  rw [pow_two,mul_apply_eq_comp]
  simpa only [sub_add_cancel] using E.add (squareCosts μ) (pure j)

theorem read_high (k : α) : High (Square μ) (ν.map e.exp.symm)
    (atHeight (d-a k) (sys.R.source e ν σ (slot T x (m k)))) := by
  let := hν
  have E := pure_squares H v sys hν b list fit le x active pure
  have D₀ := E.derivative (squareCosts μ) H (i (v k))
  simpa only [sub_sub_cancel] using
    D₀.sub (squareCosts μ) (first H v sys hν b list fit k x (le k) active)

end Ordered

end QINilpotent.PaperI
