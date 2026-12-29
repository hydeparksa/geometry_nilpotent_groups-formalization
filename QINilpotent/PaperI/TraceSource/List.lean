module

public import QINilpotent.PaperI.TraceSource.Costs

/-! Correspondence between physical row powers and box estimates on a given free list. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}

variable {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    (F : Geometry.Free.Model V E.n) (v : Basis κ ℝ V) (x : κ → L)

abbrev Run :=
  let r := F.hom E.C E.bound (v.constr ℝ x)
  Trial (action S r) F.e (fun j => F.i (v j))
    (fun j => E.P (x j)) (fun j => E.mark (x j)) T (fun l => E.u l ∘ r) (fun u => E.k u ∘ r)

variable (tr : E.Run F v x) {σ : DyadicLaw F.G} {a : κ → ℝ}
    (b : Letters σ F.e (fun j => F.i (v j)) a)

omit [Fintype κ] in
theorem run_ray (j : κ) :
    RayPower F.e (fun y p => size p (tr.R.row l y)) (F.i (v j)) t ↔
      RayPower e (costs E.u l) (x j) t := by
  rw [tr.rows]
  exact power_on_letter E.C F v x E.bound (w := costs E.u l) j

include b
theorem run_box (h : ∀ l ∈ X, ∀ j, ∃ t, a j*t ≤ s ∧ RayPower e (costs E.u l) (x j) t) :
    OnBox σ tr.R X s := by
  intro l hl
  refine tr.toSystem.row_box F.H v b _ fun j => ?_
  obtain ⟨t,ht,hr⟩ := h l hl j
  exact ⟨t,ht,(power_on_letter E.C F v x E.bound (w := costs E.u l) j).mpr hr⟩

theorem run_high (j : κ) (ht : 0 < t) (ht' : t < a j) (hf : Boxes μ σ 1 tr.R.f)
    [IsProbabilityMeasure μ]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
    (hh : High (Square μ) (ν.map F.e.exp.symm) (observe ν σ F.e t (tr.R.first.map l))) :
    RayPower e (costs E.u l) (x j) (t/a j) := by
  have old := (hf.map l).cost (tr.R.first.map l)
  exact (power_on_letter E.C F v x E.bound (w := costs E.u l) j).mp
    (tr.toSystem.power F.H v b hν old ht (high_bounded hh) j ht').1

omit b [Fintype κ] in
theorem run_arm (j : κ) (ha : 0 < a j)
    (h : ∀ l ∈ X, ∃ t, a j*t ≤ s ∧ RayPower e (costs E.u l) (x j) t) :
    OnArm F.e tr.R (F.i (v j)) (a j) X s := by
  intro l hl
  obtain ⟨t,ht,hr⟩ := h l hl
  exact (E.run_ray F v x tr j).mpr (hr.raise ((le_div_iff₀' ha).mpr ht))

end Source

end QINilpotent.PaperI.Traces
