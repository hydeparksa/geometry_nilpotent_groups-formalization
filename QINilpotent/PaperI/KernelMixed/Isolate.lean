module

public import QINilpotent.PaperI.KernelMixed.Middle

/-! Differentiate in the prescribed order, subtract the differentiated
error and lower the height twice. The marked term is the one row read
by the chosen square. -/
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
    {s h : ℝ} (hh : 0 ≤ h) (sum : s + 17 / 24 < 1 + h)
    (b a : α) (fresh : ∀ k, RayPower e (fun g r => size r (u (A.p k) g))
      (i (v a)) (17 / 24))
    (fit : ∀ k, A.x k (m b) ≠ 0 → ∀ j,
      RayPower e (fun g r => size r (u (A.x k) g)) (i (v j)) s)
    [FiniteDimensional ℝ U]
    (M : High (Square μ) (ν.map e.exp.symm) (observe ν σ e 2 sys.R.third))

include H list ht ht' active hν raw M

theorem interior_zero :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e 0 ((sys.equations a).interior (m b))) := by
  let := hν
  let I := list.letter sys.R.strong sys.R.P
  have K := (M.derivative (squareCosts μ) H (i (v b))).derivative (squareCosts μ) H (i (v a))
  have E := error_high A H v sys hν list ht ht' raw active b
  rw [hessian ν σ (stratifiedLaw H) (I b) (I a) (sys.equations b) (sys.equations a),
    show (2:ℝ)-1 = 1 by norm_num,sub_self,sys.marks b] at K
  simpa only [add_sub_cancel_right] using
    K.sub (squareCosts μ) (E.derivative (squareCosts μ) H (i (v a)))

include hh sum fresh fit

theorem isolate (j : ι) (square : m a = A.s j) (ne : A.x j (m b) ≠ 0) :
    High (Square μ) (ν.map e.exp.symm) (atHeight h (sys.R.source e ν σ (A.x j))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have Z := interior_zero A H v sys hν list ht ht' raw active b a M
  have Z' := (Paid.of_varies _ Z).higher hh
  have Y := middle A H v sys hν list ht' active hh sum b a fresh fit
  have L := sys.R.shift_paid sh (stratifiedLaw H) hν ((sys.equations a).lower (m b)) hh
  rw [sys.R.at_source]
  apply Paid.observe_high
  apply (((Y.sub L).sub Z').mul (A.x j (m b))⁻¹).congr
  intro g ω
  simp only [Potential.interior,sys.marks,square,A.last]
  field_simp
  ring

end Kernels

end QINilpotent.PaperI
