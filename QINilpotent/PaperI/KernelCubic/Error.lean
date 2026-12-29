module

public import QINilpotent.PaperI.KernelCubic.Parts
public import QINilpotent.PaperI.OrderedPaid.Second

/-! The linear errors on all unit arms come from the same raw box. The
diagonal calculation pays for the cubic in the weak first equation. -/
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

include H list ht active

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    [IsProbabilityMeasure μ] in
theorem active_boxes (k : ι) :
    Boxes μ σ t (fun g ω => A.x k (sys.R.f g ω)) :=
  scalar_boxes (sys.R.first.map (A.x k)) ht
    (sys.row_box H v list _ fun j => ⟨_,(one_mul t).le,active k j⟩)

include hν ht' raw

theorem error_high [FiniteDimensional ℝ U] (j : α) :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e 1 ((sys.equations j).error)) := by
  have box (l : Dual ℝ U) : BoxCost 1 (sample σ (sys.R.row l)) :=
    sys.row_box H v list l fun r => ⟨1,by norm_num, raw l r⟩
  have aff := sys.linear_paid H v hν list zero_lt_one (fun _ => le_rfl) box
    (Module.finBasis ℝ U) j
  have arr := cubic H ν hν (list.letter sys.R.strong sys.R.P j) (sys.equations j)
    ht' A (active_boxes A H v sys list ht active) (Boxes.of_rows sys.R.first zero_le_one box)
  apply Paid.observe_high
  apply (aff.add (arr.mul (1/3))).congr
  intro g ω
  simp only [Potential.error]
  ring

end Kernels

end QINilpotent.PaperI
