module

public import QINilpotent.PaperI.ExteriorWeight.Pair

/-! On the first pair use the second derivative on the shorter arm.
The long-letter relation gives a pure power on the other arm. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι) (j : ι)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {a : Bool → ℝ} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (fun l : Bool => cond l 5 3))
    (whole : ∀ b : ℝ, 1/3 < b → Ray e u (i (v false)) (A.x j) b)
    (pas : ∀ b : ℝ, 1/5 < b → Ray e u (i (v true)) (A.x j) b)
    (meas : ∀ b : ℝ, 2/3 < b → Ray e u (i (v true)) (A.p j) b)
    (act : m false = A.e j) (mark : m true = A.s j)

include H sys hν raw list whole pas meas act mark

theorem read_first {N : ℕ}
    (hi : High (Square μ) (ν.map e.exp.symm)
      ((D (stratifiedLaw H) (i (v true)) ^ (N+1)) (atHeight 1 (sys.R.source e ν σ (A.x j))))) :
    High (Square μ) (ν.map e.exp.symm) (atHeight 1 (sys.R.source e ν σ (A.x j))) := by
  let w := fun l : Bool => cond l (5:ℝ) 3
  have hx (l : Bool) : Ray e u (i (v l)) (A.x j) ((3/2)/w l) := by
    cases l
    · exact whole _ (by norm_num [w])
    · exact pas _ (by norm_num [w])
  have hp (l : Bool) : Ray e u (i (v l)) (A.p j) (4/w l) := by
    cases l
    · exact (raw _ false).raise (by norm_num [w])
    · exact meas _ (by norm_num [w])
  have le (l : Bool) : w l ≤ 6 := by cases l <;> norm_num [w]
  have E := first A j H v sys hν list raw le hx hp (by norm_num)
  let _ := hν
  have J := (E false).derivative (squareCosts μ) H (i (v false))
  rw [map_sub,act,show (6:ℝ)-w false=w false by norm_num [w]] at J
  have first' := J.add (squareCosts μ) (own H v sys hν list false (slot T (A.e j) (A.e j)))
  rw [sub_add_cancel] at first'
  have K := E true
  rw [mark,A.slot_s,show (6:ℝ)-w true=1 by norm_num [w]] at K
  have right := (K.power_D (squareCosts μ) H (i (v true)) (N+1)).add (squareCosts μ) hi
  rw [map_sub,sub_add_cancel] at right
  have mid : High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e 6 (sys.R.second (A.e j))) := by
    apply High.of_powers H (squareCosts μ) v
    rintro (_|_)
    · exact ⟨2,by rw [pow_two,mul_apply_eq_comp]; exact first'⟩
    exact ⟨N+1+1,by rw [pow_succ,mul_apply_eq_comp]; exact right⟩
  have h := (mid.derivative (squareCosts μ) H (i (v true))).sub (squareCosts μ) K
  simpa only [letter,sub_sub_cancel] using h

end Exterior

end QINilpotent.PaperI
