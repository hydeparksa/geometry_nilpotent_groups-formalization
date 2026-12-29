module

public import QINilpotent.PaperI.ExteriorWeight.Pair

/-! On the middle pair the first equation at the bottom has no mark.
Move its derivative past the reading derivative by nilpotence. -/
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
    {z : ℝ} (hz : 0 < z)
    (list : Letters σ e (fun j => i (v j)) (fun _ => z))
    (whole : ∀ l, ∀ b : ℝ, 1/3 < b → Ray e u (i (v l)) (A.x j) b)
    (meas : ∀ l, ∀ b : ℝ, 2/3 < b → Ray e u (i (v l)) (A.p j) b)
    (zero : m false ∈ both A j) (mark : m true = A.s j)

include H sys hν raw hz list whole meas zero mark

theorem read_middle :
    ∃ B : ℕ, High (Square μ) (ν.map e.exp.symm)
      ((D (stratifiedLaw H) (i (v false)) ^ (B+1)) (atHeight 1 (sys.R.source e ν σ (A.x j)))) := by
  let x := z/3+1/3
  let p := z*(2/3)+1/3
  have hx (l : Bool) := whole l (x/z) ((lt_div_iff₀ hz).mpr (by unfold x; linarith))
  have hp (l : Bool) := meas l (p/z) ((lt_div_iff₀ hz).mpr (by unfold p; linarith))
  have E := first A j H v sys hν list raw (fun _ => by linarith : ∀ _ : Bool, z ≤ z+1)
    hx hp (by unfold x p; linarith)
  have J := E false
  rw [slot_zero A j zero,map_zero,show atHeight (z+1-z) (0 : Family e μ) = 0 from
    map_zero (heightMap _ _ _),sub_zero] at J
  have K := E true
  rw [mark,A.slot_s,add_sub_cancel_left] at K
  let _ := hν
  have left := (High.pass_D (squareCosts μ) H (k := 1) (X := i (v false))
    (by rw [pow_one]; exact J) (i (v true)))
  have right := K.power_D (squareCosts μ) H (i (v false)) (1+c)
  rw [map_sub] at right
  have out := left.sub (squareCosts μ) right
  rw [sub_sub_cancel,Nat.add_comm 1] at out
  exact ⟨c,out⟩

end Exterior

end QINilpotent.PaperI
