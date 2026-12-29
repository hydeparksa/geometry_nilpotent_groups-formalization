module

public import QINilpotent.PaperI.LoopKappa.High

/-! The sublinear drift test improves the physical second coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {y : Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun b => j (v b)) x y T g k)
    (hx : x true = f.e i) (hy : x false = 0)
variable (letters : Letters σ e (fun b => j (v b)) (weights a))
    (mt : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v false)) (half f l))
    (ms : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v true))
      ((f.w l:ℝ) / ((f.w i:ℝ)+1/2)))
    (rt : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v false)) (1/2))
    (rs : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v true)) 1)
variable (zero : ∀ g, k 0 g 2 = 0)
    (κ : AtHeight f (fun l d => RayPower e (k (f.e l)) (j (v false)) d) h)
    (ray : RayPower e (fun x p => size p (g (y false) x)) (j (v false)) w)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable (base : RayPower e (k (f.e i)) (j (v false)) 1)
    (little : LittleRay e (j (v false)) (k (f.e i)))
include z H tr hx hy letters mt ms rt rs zero κ ray hν base little

set_option maxHeartbeats 600000 in
theorem improve : RayPower e (k (f.e i)) (j (v false)) u := by
  let R := tr.R
  have I : Letter e σ S (j (v true)) a := letters.letter R.strong R.P true
  have J : Letter e σ S (j (v false)) 1 := letters.letter R.strong R.P false
  have m := measured z H v tr letters mt ms
  have hf := full H v tr letters rt rs
  have hi := (tr.marks true).trans hx
  have hd := high z H v tr hx hy letters mt ms rt rs zero κ ray hν
  have hr : 0 < u := lt_trans (by linarith : 0 < (1:ℝ)/2) ((le_max_left _ _).trans_lt z.raw)
  have old : ∀ b : ℝ, 1 < b → HalfArms σ e (fun x => j (v x)) b (R.second (f.e i)).field := by
    rintro b hb (_|_)
    · have h₀ : RayPower e (fun g p => size p ((tr.R.second (f.e i)).field g))
          (j (v false)) 1 := by simp_rw [tr.secondary]; exact base
      refine ((ray_arm (tr.R.second (f.e i)).regular h₀).half J.nonneg
        ((mul_one _).le.trans hb.le)).congr ?_
      intro n t _
      rw [sample,J.dilation]
    exact old_spatial z m hf I (tr.equations true) hi hb
  have err : Returns.DefectCost σ S (R.second (f.e i)).field u := by
    refine defect_cost H v letters tr.marking m _ ?_
      (fun l n hl => (pair_left f i l n hl).trans z.pair.le)
    rintro (_|_)
    · rw [hy,map_zero]
      intro B hB
      exact CostOn.zero.congr fun n g _ => by
        apply Lp.ext
        exact (Lp.coeFn_zero _ _ _).trans (R.row_ae 0 _).symm
    rw [hx]
    exact mark_cost z m
  have hh : LittleRay e (j (v false)) (fun g p => size p ((tr.R.second (f.e i)).field g)) := by
    simp_rw [tr.secondary]; exact little
  have he := drift_bound H v letters hν (tr.R.second (f.e i)).continuous R.P false hr z.old
    (second_one R _) old err hd hh
  simp only [tr.secondary,weights,Bool.cond_false,div_one] at he
  exact he

end Kappa

end QINilpotent.PaperI.Loops
