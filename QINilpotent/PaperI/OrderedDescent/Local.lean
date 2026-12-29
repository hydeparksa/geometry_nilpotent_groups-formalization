module

public import QINilpotent.PaperI.OrderedDescent.Input

/-! The local gain and the first elimination. We take an exponent just
above a half for the missing block on the whole list. This avoids any
need to attain its infimum at a half. -/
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

theorem equations_local {h w q d : ℝ}
    (hh : 0 ≤ h) (wh : w < 1/2) (low : 2/3 ≤ q) (up : q ≤ 3/4) (lt : w < 2*q-1)
    (len : d < 1+h) (rb : w+d < 1+h) (own : w+q < 1+h)
    (reg : ∀ a j, Ray e u (i (v a)) (F.x j) w)
    (blk : ∀ a j, Ray e u (i (v a)) (read F j) d) :
    Local H v (ν.map e.exp.symm) A
      (fun j => atHeight h (sys.R.source e ν σ (F.x j)))
      (fun k => atHeight h (sys.R.source e ν σ (read F k)))
      (fun l => observe ν σ e (1+h) (sys.R.second (F.e l)))
      (observe ν σ e (2+h) sys.R.third) := by
  let p : Prices F := ⟨fun _ => w,d,fun _ => q⟩
  have fit (a : α) : p.Fit e u (i (v a)) :=
    ⟨reg a,blk a,b.read_local sys red low up lt reg a⟩
  have rr (j k : ι) : p.regular j + p.regular k < 1+h := by
    change w+w < _
    linarith
  have length (k : Components F) : p.cost k < 1+h := by
    rcases k with k|k|k
    · change w < _; linarith
    · exact len
    change q < _; linarith
  have three (j k : ι) (l : Components F) : p.regular j + p.regular k + p.cost l < 2+h := by
    change w+w+p.cost l < _
    linarith [length l]
  exact (localRows H v hν list red fit hh rr sys b.raw
    (fun _ => rb) (fun _ => own) length three).recover red

theorem block_gain {d : ℝ} (hd : 1/2 < d) (lt : d < 1) (a : α) (j : Axis F) :
    Ray e u (i (v a)) (read F j) d := by
  let := hν
  have core := equations_local H v sys hν list red b
    (h := d) (q := 3/4) (d := 1) (by linarith) b.half (by norm_num) le_rfl
    (by linarith [b.half]) (by linarith) (by linarith [b.half]) (by linarith [b.half])
    b.regular (fun _ _ => b.raw _ _)
  have E := core.block red j fun l =>
    torsion_of_derivative _ (squareCosts μ) H
      (fresh H v sys list ν (A.p l) (b.distinguished sys _ l (A.square_eq l) j)
        (by linarith : (1:ℝ)*(1/2) < d))
  exact back_unit H v sys hν list b.raw (fun _ => le_rfl) (by linarith) lt E a rfl

end Ordered

end QINilpotent.PaperI
