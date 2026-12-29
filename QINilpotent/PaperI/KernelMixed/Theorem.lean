module

public import QINilpotent.PaperI.KernelMixed.Isolate
public import QINilpotent.PaperI.OrderedDescent.Primitive
public import QINilpotent.PaperI.OrderedRay.Return

/-! The mixed derivative argument in §15 takes just two steps. The fresh
exponent 17/24 permits a first return at 1/4 on the whole list and then
a strict gain at zero for every active row. -/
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
    [FiniteDimensional ℝ U]
    (M : High (Square μ) (ν.map e.exp.symm) (observe ν σ e 2 sys.R.third))
    (p : ι → α) (square : ∀ j, m (p j) = A.s j)
    (fresh : ∀ j k, RayPower e (fun g r => size r (u (A.p k) g))
      (i (v (p j))) (17 / 24))
    (exclude : ∀ j, (∃ x : Hilbert μ, PolyMoments μ x ∧
      ∀ g, u (A.x j) g = S.T g x - x) → False)

include H list ht ht' active hν raw M square fresh

theorem quarter (b : α) (j : ι) (ne : A.x j (m b) ≠ 0) (a : α) :
    RayPower e (fun g r => size r (u (A.x j) g)) (i (v a)) (1 / 4) := by
  have K := isolate A H v sys hν list ht ht' raw active (h := 1/4) (s := t)
    (by norm_num) (by linarith) b (p j) (fresh j) (fun k _ => active k) M j (square j) ne
  exact back_unit H v sys hν list raw (fun _ => le_rfl) (by norm_num) (by norm_num) K a rfl

include exclude

theorem mixed (b : α) : m b ∈ T.first := by
  apply (A.first _).mpr
  intro j
  by_contra ne
  have fit := quarter A H v sys hν list ht ht' raw active M p square fresh b
  have K := isolate A H v sys hν list ht ht' raw active (h := 0)
    le_rfl (by norm_num : (1:ℝ)/4 + 17/24 < 1+0) b (p j) (fresh j) fit M j (square j) ne
  rw [atHeight_id] at K
  exact exclude j (Ordered.primitive H v sys hν list raw _ K)

end Kernels

end QINilpotent.PaperI
