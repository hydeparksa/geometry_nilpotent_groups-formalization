module

public import QINilpotent.PaperI.OrderedHidden.Budget
public import QINilpotent.PaperI.OrderedReader.Powers
public import QINilpotent.PaperI.OrderedRay.Space

/-! The original marking vanishes in this equation. The active arm uses
stationarity at equality and the passive arm uses the improved regular
power. Return on the original letter gives both endpoint exponents. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis (Fin 3) ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : (Fin 3) → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

namespace Hidden

variable (list : Letters σ e (fun j => i (v j)) weights)
    {t s : ℝ} (B : Trial A e (fun j => i (v j)) u t s)
    (j : ι) (hid : m 0 ∈ T.common) (square : m 2 = A.s j)
include H sys hν list B hid square

theorem marked (a : Fin 3) : High (Square μ) (ν.map e.exp.symm)
    (letter H v a (atHeight (1-weights a) (sys.R.source e ν σ (slot T (A.e j) (m a))))) := by
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · rw [A.slot_common _ hid,map_zero,show ∀ h, atHeight h (0 : Family e μ) = 0 from
      fun h => map_zero (heightMap _ _ h),map_zero]
    exact High.zero (squareCosts μ) _
  · rw [show 1-weights 1 = weights 1 by norm_num [weights]]
    exact own H v sys hν list _ _
  rw [square,A.slot_s]
  exact fresh H v sys list ν 2 (B.passive 2 (by decide) j) (by
    change 3/4*s < 1-3/4
    linarith [B.third])

theorem powers [FiniteDimensional ℝ U] (lift : m 1 = A.e j) :
    Ray e u (i (v 0)) (A.x j) (1/4) ∧ Ray e u (i (v 0)) (A.p j) (1/2) := by
  obtain ⟨b,hb,bd⟩ := exists_between (show (2:ℝ)/3 < 1-max s (t/2) by linarith [B.small])
  have lt : max s (t/2) + b < 1 := by linarith
  have E := read_high H v sys hν A.coordinates (p := price (max s (t/2)) b)
    list (B.fit hb) at_most_one _ (A.active j lt) (marked H v sys hν list B j hid square)
  constructor
  · have R := E 2
    rw [square,A.slot_s,show 1-weights 2 = 1/4 by norm_num [weights]] at R
    exact back_unit H v sys hν list B.raw at_most_one (by norm_num) (by norm_num) R 0 rfl
  have R := E 1
  rw [lift,A.slot_e,show 1-weights 1 = 1/2 by norm_num [weights]] at R
  have n := back_unit H v sys hν list B.raw at_most_one (by norm_num) (by norm_num) R 0 rfl
  exact (Submodule.neg_mem_iff (raySpace sys (i (v 0)) (1/2))).mp n

end Hidden

end Ordered

end QINilpotent.PaperI
