module

public import QINilpotent.PaperI.LoopDefect.Slope
public import QINilpotent.PaperI.PowerReturn.Window

/-! The drift argument on a finite list with a distinguished arm and sublinear second coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {u : ℝ} {f : G → Hilbert μ} {X : L}
variable {V τ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype τ] (v : Basis τ ℝ V) {a : τ → ℝ} {σ : DyadicLaw G}
    (l : Letters σ e (fun j => i (v j)) a)

variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hf : Continuous f) (P : Spatial S) (j : τ) (hs : 0 < u) (hj : u < a j)
    (h1 : f 1 = 0)
    (old : ∀ b : ℝ, a j < b → HalfArms σ e (fun j => i (v j)) b f)
    (err : Returns.DefectCost σ S f u)
    (high : High (Square μ) (ν.map e.exp.symm)
      (atHeight u (paired (e := e) ν (sample σ f) (sample_cont σ hf))))
    (little : LittleRay e (i (v j)) (fun g p => size p (f g)))

include hν H l hf P hs hj h1 old err high little in
theorem drift_bound : RayPower e (fun g p => size p (f g)) (i (v j)) (u/a j) := by
  obtain ⟨x,_,_,K,hK,b⟩ := Returns.drift_power hν H v l hf P j hs hj
    (fun r hr => old_bound P h1 err (hj.trans hr).le H v (old r hr)) err (high_bounded high)
  have he := drift_zero little ((div_lt_one (l.positive j)).mpr hj) b
  subst x
  simp only [smul_zero,sub_zero] at b
  exact ⟨K,hK,fun r hr t ht => (b r hr t ht).le⟩

end QINilpotent.PaperI.Loops
