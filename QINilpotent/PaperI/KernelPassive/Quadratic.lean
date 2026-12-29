module

public import QINilpotent.PaperI.KernelPassive.Linear

/-! At a passive marking the second comparison vanishes. The two
remaining factors are regular with sum of powers strictly below one. -/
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

include H list ht ht' active

omit [BorelSpace L] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem passive_principal {x : U} (hx : x ∈ T.first) :
    High (Square μ) (ν.map e.exp.symm) (Kernels.principal ν σ e sys.R hR x) := by
  have b (j : ι) := active_boxes A H v sys list ht active j
  have sq (j : ι) := paid_boxes (e := e) (ν := ν) (d' := 1)
    (product_varies (sys.R.first.map (A.x j)) (sys.R.first.map (A.x j)))
    (times (b j) (b j)) (by linarith)
  apply Paid.observe_high
  apply paid_congr ((Paid.all fun j => (sq j).mul (A.p j x)).mul (1/2))
  intro g
  filter_upwards [hR.kill x hx g] with ω hw
  simp only [Potential.main,hw,Pi.zero_apply,neg_zero,zero_add,A.tensor,(A.first x).mp hx,
    zero_mul,sub_zero]
  rw [one_div,← div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end Kernels

end QINilpotent.PaperI
