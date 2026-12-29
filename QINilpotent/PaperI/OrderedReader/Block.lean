module

public import QINilpotent.PaperI.OrderedReader.Line
public import QINilpotent.PaperI.OrderedReader.Measured

/-! Reading the missing block on a distinguished letter. Its marking in
the second equation vanishes. The measured estimates at every exponent
above two thirds leave strict room in the area estimate. -/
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
    [FiniteDimensional ℝ U]
    (list : Letters σ e (fun j => i (v j)) (lengths (1/2)))
    (raw : RawRows e (fun j => i (v j)) u)
include H sys hν list raw

theorem read_missing (red : Reduced T) {t s : ℝ} (t₁ : t < 1/2) (s₁ : s < 1/3)
    (reg : ∀ k, Ray e u (i (v false)) (F.x k) s)
    (aux : ∀ k, Ray e u (i (v true)) (F.x k) t)
    (meas : ∀ l ∈ T.common.dualAnnihilator, ∀ b : ℝ, 2/3 < b → Ray e u (i (v false)) l b)
    (l : Have F) (mark : m false = square F l) (j r : Miss F) (read_at : m true = F.e r) :
    Ray e u (i (v false)) (slot T (F.e j) (F.e r)) (1/2) := by
  let z := max s (t/2)
  have zs : z < 1/3 := max_lt s₁ (by linarith)
  obtain ⟨b,hb,bd⟩ := exists_between (show (2:ℝ)/3 < 1-z by linarith)
  let p : Prices F := ⟨fun _ => z,b,fun _ => 1⟩
  have f : p.Fit e u (i (v false)) :=
    ⟨fun k => (reg k).raise (le_max_left _ _),
      fun k => meas _ (read_measured F k) b hb,fun _ => raw _ _⟩
  have a : (p.divide (1/2)).Fit e u (i (v true)) := by
    refine ⟨fun k => (aux k).raise ?_,fun k => (raw _ _).raise ?_,fun _ => (raw _ _).raise ?_⟩
    · change t ≤ z / (1/2)
      linarith [show t/2 ≤ z from le_max_right _ _]
    · change 1 ≤ b / (1/2)
      linarith
    change (1:ℝ) ≤ 1 / (1/2)
    norm_num
  have zero : slot T (F.e j) (m false) = 0 := by
    have ne : j.val ≠ l.val := fun h => j.property (h.symm ▸ l.property)
    rw [mark,slot_square,ite_eq_right ne]
  have area := p.missing red j (d := 2*(1/2))
    (fun _ _ => by change z+z < _; linarith)
    (fun _ => by change z+b < _; linarith)
  rw [← read_at]
  exact reader H v sys hν le_rfl (by norm_num) list raw red _ f a area (.inl zero)

end Ordered

end QINilpotent.PaperI
