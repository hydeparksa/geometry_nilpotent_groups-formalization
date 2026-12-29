module

public import QINilpotent.PaperI.OrderedDescent.Pure
public import QINilpotent.PaperI.OrderedDiagonal.Section

/-! After the second reading, the remaining pure equations hold at
height zero. This removes the terms on three distinct indices. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι} [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    [FiniteDimensional ℝ U]
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (red : Reduced T) {t s : ℝ} (b : Input F e (fun j => i (v j)) m u t s)
    {r : ι} {A : PureList r α} (all : ∀ j, Available F j) (mark : A.mark F m)
include H sys hν list red b all mark

theorem distinct
    (exclude : ∀ j, ¬High (Square μ) (ν.map e.exp.symm) (sys.R.source e ν σ (F.x j)))
    (j k : ι) (ne : j ≠ k) (nk : k ≠ r) (nj : j ≠ r) : T.T (F.e j) (F.e k) (F.e r) = 0 := by
  let := hν
  obtain ⟨w,hw,up⟩ := exists_between (show max (1/4) s < 1/3 from max_lt (by norm_num) b.third)
  obtain ⟨low,lt⟩ := max_lt_iff.mp hw
  have reg := pure_gain H v sys hν list red b all mark low lt up
  have core := equations_pure H v sys hν list red b all mark
    (h := 0) (q := 2/3) le_rfl (by linarith) le_rfl (by norm_num)
    (by linarith) (by linarith) reg
  exact core.distinct (fun l => by simpa only [atHeight_id] using exclude l)
    ⟨j,nj⟩ ⟨k,nk⟩ (fun e => ne (congrArg Subtype.val e))

end Ordered

end QINilpotent.PaperI
