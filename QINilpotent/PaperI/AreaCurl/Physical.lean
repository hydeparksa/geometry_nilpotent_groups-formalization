module

public import QINilpotent.PaperI.AreaCurl.Pair

/-! Paper I §16, equation (criticalarea), applied to the comparison system on the free pair. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {π : G →* A} {Y Z : M}

variable {σ : DyadicLaw G} {a s : ℝ} (l : Letters σ e
    (fun j => i (v j)) (fun j => cond j (2*s) a))
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}
    {m : ℕ} (C : CentralFiltration d m) (mJ : d.matches J N)
    (P : Spatial T) (hs : T.Strong) (h : PhysicalRow d T J N f α)
variable (hπ : Continuous π)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • cond j Z Y))
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsInvInvariant ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {τ : Triple U ℝ} {R : Potential (pull T π) τ} {B B' : Coefficients Ω U}
    (h₁ : Equations R e (i (v false)) B) (h₂ : Equations R e (i (v true)) B')

include C mJ P hs H l hπ phys h₁ h₂ in
theorem critical_area (hY : Y ∈ N) (hZ : Z ∈ derived d N) (comm : d.ad Y Z = 0)
    (hp : 1 ≤ s) (ha : s < a)
    (hR : ∀ b : Dual ℝ U, ∃ f : A → Hilbert μ, ∃ α : M → Hilbert μ,
      PhysicalRow d T J N f α ∧ R.row b = f ∘ π) :
    CriticalPair H ν σ (i (v false)) (i (v true)) s (a-s) R B B' := by
  refine critical_pair v l h₁ h₂ (pullSpatial P (axis H v d false Y))
    (pullStrong hs (axis_cont H v d false Y)) ?_ (by linarith) ha
  intro b
  obtain ⟨f,α,h,he⟩ := hR b
  have t := h.vertical (ν := ν) H v l C mJ P hs hπ phys hY hZ comm hp
  have u := h₁.row_velocity b 1
  have w := h₂.row_velocity b 1
  rw [he,Action.one] at u w
  have u' := t.horizontal 1
  have w' := t.vertical 1
  rw [Action.one] at u' w'
  rw [u.unique u',w.unique w',he]
  exact ⟨_,t⟩

end QINilpotent.PaperI.Areas
