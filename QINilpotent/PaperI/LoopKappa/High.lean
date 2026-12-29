module

public import QINilpotent.PaperI.LoopKappa.Boxes
public import QINilpotent.PaperI.LoopKappa.Closure
public import QINilpotent.PaperI.EstimateCharacter.Powers

/-! Eliminate the third potential by the character criterion on the two pure squares. -/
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

include z H hx hy letters mt ms rt rs zero κ ray hν

set_option maxHeartbeats 600000 in
theorem high : High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e u (tr.R.second (f.e i))) := by
  obtain ⟨_,_,t⟩ := letters.shrinks H v
  obtain ⟨τ,b⟩ := tr.terms
  have I : Letter e σ S (j (v true)) a := letters.letter tr.R.strong tr.R.P true
  have J : Letter e σ S (j (v false)) 1 := letters.letter tr.R.strong tr.R.P false
  have m := measured z H v tr letters mt ms
  have hf := full H v tr letters rt rs
  have hi := (tr.marks true).trans hx
  have hj := (tr.marks false).trans hy
  have rs' (l) : RayPower e (fun x p => size p (tr.R.row l x)) (j (v true)) 1 := by
    rw [tr.rows]; exact rs l
  have rt' (l) : RayPower e (fun x p => size p (tr.R.row l x)) (j (v false)) (1/2) := by
    rw [tr.rows]; exact rt l
  have eq := equation z m hf I (tr.equations true) hi t (stratifiedLaw H) hν (b true) rs'
  have dk := derivative z m hf I (tr.equations true) hi (stratifiedLaw H) (ν := ν)
  let M : Estimates.Family e μ := observe ν σ e (a+u) tr.R.third
  have hm : High (Square μ) (ν.map e.exp.symm) M := by
    apply High.of_powers H (squareCosts μ) v
    rintro (_|_) <;> refine ⟨2,?_⟩ <;> rw [pow_two,mul_apply_eq_comp]
    · unfold M
      refine time z m hf J (tr.equations false) hj t (stratifiedLaw H) hν (b false) rt'
        ?_ ?_ ?_ H
      · intro l d hd
        simp_rw [tr.secondary]
        exact κ l d hd
      · intro g
        rw [tr.secondary,zero]
      rw [tr.rows]
      exact ray
    unfold M
    have hh := eq.derivative (squareCosts μ) H (j (v true))
    rw [map_add] at hh
    simpa only [add_sub_cancel_right] using hh.sub (squareCosts μ) dk
  simpa only [M,add_sub_cancel_left] using eq.sub (squareCosts μ)
    (hm.derivative (squareCosts μ) H (j (v true)))

end Kappa

end QINilpotent.PaperI.Loops
