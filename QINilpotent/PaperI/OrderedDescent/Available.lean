module

public import QINilpotent.PaperI.OrderedDescent.Local

/-! The second elimination lowers the regular cost below one third.
Read the available lines again, now at two thirds, and apply exclusion
to the missing coordinates in the equations at zero. -/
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
    {u : Dual ℝ U → G → Hilbert μ} {A : FrameList F α}
    (sys : Powers.System S e (fun j => i (v j)) A.mark T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (red : Reduced T) {t s : ℝ} (b : Input F e (fun j => i (v j)) A.mark u t s)
include H sys hν list red b

theorem regular_gain {w : ℝ} (low : 1/4 < w) (lt : s < w) (up : w < 1/3) (a : α) (j : ι) :
    Ray e u (i (v a)) (F.x j) w := by
  let := hν
  obtain ⟨d,hd,dh⟩ := exists_between (show (1:ℝ)/2 < 2/3 by norm_num)
  have blk := block_gain H v sys hν list red b hd (by linarith)
  have core := equations_local H v sys hν list red b
    (h := w) (q := 3/4) (by linarith) b.half (by norm_num) le_rfl
    (by linarith [b.half]) (by linarith) (by linarith [b.half]) (by linarith [b.half])
    b.regular blk
  have E := core.regular red j fun l =>
    torsion_of_derivative _ (squareCosts μ) H
      (fresh H v sys list ν (A.p l) (b.passive _ (by rw [A.square_eq]; exact square_radical F _) j)
        (by linarith : (1:ℝ)*s < w))
  exact back_unit H v sys hν list b.raw (fun _ => le_rfl)
    (by linarith) (by linarith) E a rfl

theorem available
    (exclude : ∀ j, ¬High (Square μ) (ν.map e.exp.symm) (sys.R.source e ν σ (F.x j))) :
    ∀ j, Available F j := by
  let := hν
  obtain ⟨d,hd,dh⟩ := exists_between (show (1:ℝ)/2 < 2/3 by norm_num)
  obtain ⟨w,hw,up⟩ := exists_between (show max (1/4) s < 1/3 from max_lt (by norm_num) b.third)
  obtain ⟨low,lt⟩ := max_lt_iff.mp hw
  have blk := block_gain H v sys hν list red b hd (by linarith)
  have reg := regular_gain H v sys hν list red b low lt up
  have core := equations_local H v sys hν list red b
    (h := 0) (q := 2/3) le_rfl (by linarith) le_rfl (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) reg blk
  exact core.available red fun j => by simpa only [atHeight_id] using exclude j

end Ordered

end QINilpotent.PaperI
