module

public import QINilpotent.PaperI.KernelPassive.Quadratic

/-! All lengths are equal. Hence the measured first derivative equation
extends by linearity from the free generators to every horizontal input. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U ι α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι) [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / 2)
    (raw : RawRows e (fun j => i (v j)) u)
    (active : ∀ k j, RayPower e (fun g r => size r (u (A.x k) g)) (i (v j)) t)
    [FiniteDimensional ℝ U] (hR : ProperK sys.R)
    (P : V →ₗ[ℝ] U) (mark : ∀ j, m j = P (v j))

include H list ht ht' active hν raw mark hR

theorem directional (a : V) :
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) (i a) (observe ν σ e 2 sys.R.third) -
        Kernels.principal ν σ e sys.R hR (P a)) := by
  let L : V →ₗ[ℝ] Family e μ :=
    (((D (stratifiedLaw H)).flip (observe ν σ e 2 sys.R.third)).comp i) -
      (Kernels.principal ν σ e sys.R hR).comp P
  have K (j : α) : High (Square μ) (ν.map e.exp.symm) (L (v j)) := by
    change High _ _ (D (stratifiedLaw H) (i (v j)) (observe ν σ e 2 sys.R.third) -
      observe ν σ e 1 (sys.R.main_varies (P (v j))))
    rw [first_observation ν σ (stratifiedLaw H) (list.letter sys.R.strong sys.R.P j)
      (sys.equations j),show (2:ℝ)-1 = 1 by norm_num,sys.marks,mark,
      add_sub_cancel_left]
    exact error_high A H v sys hν list ht ht' raw active j
  change High _ _ (L a)
  rw [← v.sum_repr a,_root_.map_sum]
  exact High.sum (squareCosts μ) _ fun j _ => by
    rw [map_smul]
    exact (K j).smul (squareCosts μ) _

theorem passive_derivative (a : V) (ha : P a ∈ T.first) :
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) (i a) (observe ν σ e 2 sys.R.third)) := by
  have K := directional A H v sys hν list ht ht' raw active hR P mark a
  have p := passive_principal (ν := ν) A H v sys list ht ht' active hR ha
  simpa only [sub_add_cancel] using K.add (squareCosts μ) p

end Kernels

end QINilpotent.PaperI
