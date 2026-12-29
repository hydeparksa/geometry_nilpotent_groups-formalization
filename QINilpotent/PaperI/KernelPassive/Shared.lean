module

public import QINilpotent.PaperI.KernelPassive.First
public import QINilpotent.PaperI.KernelRank.Tensor
public import QINilpotent.PaperI.KernelSymbol.Theorem

/-! A fixed lifted reference gives compatible scalar systems. No relation
between diagonal frames at different measurements is required. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U Z α : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (T : Triple U Z) [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}


structure Shared (S : Action G (Hilbert μ)) (e : ExpChart G L) (X : α → L)
    (m : α → U) (T : Triple U Z) (u : Dual ℝ U → G → Hilbert μ) where
  sys : ∀ q, Powers.System S e X m (slice T q) u
  linear : ∀ g ω, ∃ l : Dual ℝ (Dual ℝ Z), ∀ q, (sys q).R.M g ω = l q
  exactK : ∀ q, ProperK (sys q).R

variable (R : Shared S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    (P : V →ₗ[ℝ] U) (mark : ∀ j, m j = P (v j)) (covers : P.range = total T)
    (raw : RawRows e (fun j => i (v j)) u)
    (fit : ∀ q, Maximal T q → q ≠ 0 →
      ∃ (ι : Type*) (_ : Fintype ι) (_ : DecidableEq ι) (A : Diagonal (slice T q) ι) (t : ℝ),
        0 ≤ t ∧ t < 1 / 2 ∧
        ∀ k j, RayPower e (fun g r => size r (u (A.x k) g)) (i (v j)) t)

include H hν list mark covers raw fit

theorem shared_high (q : Dual ℝ Z) :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e 2 (R.sys q).R.third) := by
  let := hν
  let M := Kernels.reading ν σ e (fun p => (R.sys p).R.third) R.linear 2
  change High _ _ (M q)
  refine commonM H v (Module.finBasis ℝ (Dual ℝ Z)) M _ (pencil T) P covers ?_ q
  intro p hp a ha
  by_cases zero : p = 0
  · rw [zero,map_zero,map_zero]
    exact High.zero (squareCosts μ) _
  obtain ⟨ι,_,_,A,t,ht,ht',active⟩ := fit p hp zero
  rw [← slice_ker] at ha
  exact passive_derivative A H v (R.sys p) hν list ht ht' raw active (R.exactK p)
    P mark a ha

end Kernels

end QINilpotent.PaperI
