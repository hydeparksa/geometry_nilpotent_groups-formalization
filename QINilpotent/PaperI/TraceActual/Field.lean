module

public import QINilpotent.PaperI.TracePlan.Costs

/-! The list may have missing horizontal directions. Apply the physical area estimates to the actual row and identify its velocity by differentiation at the identity. -/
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

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)

variable [IsProbabilityMeasure μ]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    (ν : Measure F.G) [IsHaarMeasure ν]


include b in
theorem field (l : Dual ℝ U) :
    AreaEstimate F.e e E.D E.N A.list weights ν σ E.spatial E.strong
      (F.cont E.C E.bound (v.constr ℝ A.list)) (E.u l) := by
  obtain ⟨_,h⟩ := E.row l
  exact h.area E.C E.inner E.spatial E.strong F.H v b (F.cont _ _ _)
    (F.letter _ _ _ _) ν A.in_list (by
      rintro (_|j)
      · exact Or.inr ⟨rfl,A.derived⟩
      exact Or.inl rfl)

omit [IsProbabilityMeasure μ] [MeasurableSpace F.L] [BorelSpace F.L]
    [MeasurableSpace F.G] [BorelSpace F.G] in
theorem speed_eq (j : Option κ) {α : L → Hilbert μ}
    (h : PhysicalRow e S E.D E.N (E.u l) α) :
    (tr.equations j).speed l = α (A.list j) := by
  have phys := F.letter E.C E.bound v A.list
  have into := hom_in F.H v phys E.inner A.in_list
  have he := (tr.equations j).row_velocity l 1
  rw [tr.rows,Action.one] at he
  have hh := h.along into (A.in_list j) (phys j) 1
  rw [Action.one] at hh
  exact he.unique hh

include b in
theorem paid_row (l : Dual ℝ U) :
    Paid F.e ν σ μ 1 (fun g ω => l (tr.R.f g ω)) := by
  have he := A.field F v b ν l
  refine ⟨_,sample_cont σ (regular_base (he.regular 0)).continuous,?_,he.high⟩
  intro n g
  have h := tr.R.row_ae l (σ.act (n:ℤ) g)
  rw [tr.rows] at h
  exact h

end Plan

end QINilpotent.PaperI.Traces
