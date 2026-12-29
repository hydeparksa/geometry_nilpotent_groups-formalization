module

public import QINilpotent.PaperI.OrderedDescent.Input

/-! On the list for one fixed lift we only improve the other regular
coordinates. The omitted radical reading remains at its raw cost. -/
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

theorem equations_pure {h w q : ℝ}
    (hh : 0 ≤ h) (wh : w < 1/2) (low : 2/3 ≤ q) (up : q ≤ 3/4) (lt : w < 2*q-1)
    (own : w+q < 1+h)
    (reg : ∀ a (j : Rest r), Ray e u (i (v a)) (F.x j) w) :
    Pure H v (ν.map e.exp.symm) F A
      (fun j => atHeight h (sys.R.source e ν σ (F.x j)))
      (fun l => observe ν σ e (1+h) (sys.R.second (F.e l))) := by
  let p : Prices F := ⟨fun j => if j = r then t else w,1,
    fun j => if j.val = r then 1 else q⟩
  have fit (a : α) : p.Fit e u (i (v a)) := by
    refine ⟨?_,fun _ => b.raw _ _,?_⟩
    · intro j
      change Ray _ _ _ _ (if j = r then t else w)
      split
      · exact b.regular a j
      next ne => exact reg a ⟨j,ne⟩
    intro l
    change Ray _ _ _ _ (if l.val = r then 1 else q)
    split
    · exact b.raw _ _
    next ne => exact b.read_pure sys all mark low up lt reg a ⟨l,ne⟩
  have ls (j : ι) : p.regular j < 1/2 := by
    change (if j = r then t else w) < 1/2
    split
    · exact b.half
    exact wh
  have rr (j k : ι) : p.regular j + p.regular k < 1+h := by linarith [ls j,ls k]
  apply pureRows H v hν list red fit hh rr sys all mark
  intro l
  simpa only [p,ite_eq_right l.property] using own

theorem pure_gain {w : ℝ} (low : 1/4 < w) (lt : s < w) (up : w < 1/3)
    (a : α) (j : Rest r) : Ray e u (i (v a)) (F.x j) w := by
  let := hν
  have core := equations_pure H v sys hν list red b all mark
    (h := w) (q := 3/4) (by linarith) b.half (by norm_num) le_rfl
    (by linarith [b.half]) (by linarith [b.half]) (fun a l => b.regular a l)
  have E := core.regular j fun l =>
    torsion_of_derivative _ (squareCosts μ) H
      (fresh H v sys list ν (A.p l) (b.passive _ (by rw [mark.2.2]; exact square_radical F _) j)
        (by linarith : (1:ℝ)*s < w))
  exact back_unit H v sys hν list b.raw (fun _ => le_rfl)
    (by linarith) (by linarith) E a rfl

end Ordered

end QINilpotent.PaperI
