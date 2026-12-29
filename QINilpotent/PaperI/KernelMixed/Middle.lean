module

public import QINilpotent.PaperI.KernelMixed.Area

/-! The regular pair is always strictly below one. The other area needs
the improved incoming bound only for rows seen by the input marking. -/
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

include H list

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    [IsProbabilityMeasure μ] in
theorem arm_bound (l : Dual ℝ U)
    (p : ∀ j, RayPower e (fun g r => size r (u l g)) (i (v j)) s) (j : α) :
    RowBound sys.R e σ (i (v j)) 1 l s where
  box := sys.row_box H v list _ fun n => ⟨_,(one_mul s).le,p n⟩
  ray := by rw [div_one,sys.rows]; exact p j

include ht' active hν hh sum fresh fit

theorem middle :
    Paid e ν σ μ h (fun g ω =>
      T.T (sys.R.f g ω) ((sys.B a).v (sys.R.P.shift g ω)) (m b)) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  let I := list.letter sys.R.strong sys.R.P a
  have E := sys.equations a
  have first (k : ι) := mixed_area I E sh (stratifiedLaw H) hν
    (arm_bound H v sys list _ (active k) a)
    (m := A.x k) (v := t) (by rw [sys.rows]; exact active k a) hh (by linarith)
  have last (k : ι) : Paid e ν σ μ h (fun g ω =>
      A.x k (m b) * (A.x k (sys.R.f g ω) * A.p k ((sys.B a).v (sys.R.P.shift g ω)))) := by
    by_cases ne : A.x k (m b) = 0
    · exact Paid.of_zero fun _ _ => by rw [ne,zero_mul]
    exact (mixed_area I E sh (stratifiedLaw H) hν
      (arm_bound H v sys list _ (fit k ne) a)
      (m := A.p k) (by rw [sys.rows]; exact fresh k) hh sum).mul _
  refine (Paid.all fun k => ((first k).mul (A.p k (m b))).sub (last k)).congr ?_
  intro g ω
  rw [A.tensor]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Kernels

end QINilpotent.PaperI
