module

public import QINilpotent.PaperI.OrderedReader.Powers

/-! The original arm has length exponent one. The second arm reads a
row at weight q. At exactly twice that height its pure square is paid
by stationarity, giving the endpoint estimate on the original arm. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}

noncomputable def Prices.divide (p : Prices F) (q : ℝ) : Prices F where
  regular j := p.regular j / q
  block := p.block / q
  line l := p.line l / q

theorem Prices.cost_divide (p : Prices F) (q : ℝ) (k : Components F) :
    (p.divide q).cost k = p.cost k / q := by
  rcases k with k|k|k <;> rfl

def lengths (q : ℝ) : Bool → ℝ
  | false => 1
  | true => q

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
    [FiniteDimensional ℝ U] {q : ℝ} (low : 1/2 ≤ q) (up : q < 1)
    (list : Letters σ e (fun j => i (v j)) (lengths q))
    (raw : RawRows e (fun j => i (v j)) u)
include H sys hν up low list raw

theorem reader (red : Reduced T) (x : U) {p : Prices F}
    (initial : p.Fit e u (i (v false))) (aux : (p.divide q).Fit e u (i (v true)))
    (active : ∀ k l, T.T x (vectors F k) (vectors F l) ≠ 0 → p.cost k + p.cost l < 2*q)
    (mark : slot T x (m false) = 0 ∨
      ∃ s < 2*q-1, Ray e u (i (v false)) (slot T x (m false)) s) :
    Ray e u (i (v false)) (slot T x (m true)) q := by
  have fit (k : Components F) (j : Bool) :
      Ray e u (i (v j)) (readings F k) (p.cost k / lengths q j) := by
    cases j
    · rw [lengths,div_one]; exact initial.component k
    rw [lengths,← p.cost_divide]
    exact aux.component k
  have le (j : Bool) : lengths q j ≤ 2*q := by
    cases j <;> rw [lengths] <;> linarith
  have sq (j : Bool) : High (Square μ) (ν.map e.exp.symm)
      (letter H v j (atHeight (2*q-lengths q j) (sys.R.source e ν σ (slot T x (m j))))) := by
    cases j
    · rcases mark with zero | ⟨s,hs,r⟩
      · rw [zero,map_zero,show atHeight (2*q-lengths q false) (0 : Family e μ) = 0 from
          map_zero (heightMap _ _ _), map_zero]
        exact High.zero (squareCosts μ) _
      exact fresh H v sys list ν false r (by rw [lengths]; linarith)
    rw [show 2*q - lengths q true = lengths q true by rw [lengths]; ring]
    exact own H v sys hν list _ _
  have E := read_high H v sys hν (coordinates F red) (p := p.cost) list fit le x active sq true
  rw [show 2*q-lengths q true = q by rw [lengths]; ring] at E
  exact back_unit H v sys hν list raw (fun j => by cases j; exact le_rfl; exact up.le)
    (by linarith) up E false rfl

end Ordered

end QINilpotent.PaperI
