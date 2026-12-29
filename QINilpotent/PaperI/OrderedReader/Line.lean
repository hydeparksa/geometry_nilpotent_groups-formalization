module

public import QINilpotent.PaperI.OrderedReader.Arms
public import QINilpotent.PaperI.OrderedRay.Space
public import QINilpotent.PaperI.OrderedRay.Span

/-! One argument for both readings of an available line. Only the
original marked row and that line's regular coordinate need the
improvement in the second reading. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] {q : ℝ} (low : 2/3 ≤ q) (up : q ≤ 3/4)
    (list : Letters σ e (fun j => i (v j)) (lengths q))
    (raw : RawRows e (fun j => i (v j)) u)
include H sys hν up low list raw
variable (red : Reduced T) {t : ℝ} (t₀ : 0 ≤ t) (t₁ : t < 1/2)
    (reg : ∀ j k, Ray e u (i (v j)) (F.x k) t)
include red t₀ t₁ reg

theorem read_line (l : Have F) (mark : m true = F.e l)
    {w : ℝ} (lt : w < 2*q-1)
    (self : Ray e u (i (v false)) (F.x l) w)
    (orig : Ray e u (i (v false)) (slot T (F.e l) (m false)) w) :
    Ray e u (i (v false)) (diagRead F l) q := by
  let z := max w (t*q)
  let p : Prices F := ⟨fun j => if j = l.val then z else t,1,fun _ => 1⟩
  have pos : 0 < q := by linarith
  have small : z < 2*q-1 := max_lt lt (by nlinarith)
  have rar (j : ι) : p.regular j < 1/2 := by
    change (if j = l.val then z else t) < 1/2
    split <;> linarith
  have init : p.Fit e u (i (v false)) := by
    refine ⟨?_,fun k => raw _ _,fun h => raw _ _⟩
    intro k
    change Ray _ _ _ _ (if k = l.val then z else t)
    split
    · subst k
      exact self.raise (le_max_left _ _)
    exact reg _ _
  have aux : (p.divide q).Fit e u (i (v true)) := by
    have hr : 1 ≤ 1/q := (le_div_iff₀ pos).mpr (by linarith)
    refine ⟨?_,fun k => (raw _ _).raise hr,fun h => (raw _ _).raise hr⟩
    intro k
    refine (reg _ _).raise ((le_div_iff₀ pos).mpr ?_)
    change t*q ≤ if k = l.val then z else t
    split
    · exact le_max_right _ _
    nlinarith
  have own : p.regular l + p.line l < 2*q := by
    change (if l.val = l.val then z else t) + 1 < 2*q
    rw [ite_eq_left rfl]
    linarith
  have area := p.line_some red l (fun j k => by linarith [rar j,rar k]) own
  have h := reader H v sys hν (by linarith) (by linarith) list raw red _ init aux
    area (.inr ⟨w,lt,orig⟩)
  rw [mark] at h
  exact diag_mem (raySpace sys (i (v false)) q) l
    (fun k => (reg false k).raise (by linarith)) h

end Ordered

end QINilpotent.PaperI
