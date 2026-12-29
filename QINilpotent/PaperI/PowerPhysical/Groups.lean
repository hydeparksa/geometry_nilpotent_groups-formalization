module

public import QINilpotent.PaperI.PowerPhysical.Free

/-! Powers on the two physical subgroups. The proof uses the free model only for the chosen finite list. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {F : Cocycle μ G d}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable {U Z κ : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] [Fintype κ]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))

include Q C h mom in
theorem physical_powers :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0)
      (f : Flag.Frame (tensor V q) κ),
    let b := h.firstMap D C I hn
    let F₀ := residual S θ V C b
    TwoSlow (tensor V q) (chain F₀ 1) →
    GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
      (fun l => errorSize V l e S θ) (b.D C) (b.DOver V C (tensor V q).first) := by
  classical
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn q kill f b F₀ off
  have bounds := inner_bounds (D := D) C h mom I V hn
  refine ListPowers.groups C (b.exp_mem C) (C.exp_mem (b.over_closed V (tensor V q).first))
    (fun _ hg => hg.1) bounds.length (b.marking_onto V) ?_
  intro ι _ X w hx span marks
  let n := c+m+1
  obtain ⟨W⟩ := Free.exists_model (ι → ℝ) (show 0 < n by unfold n; omega)
  let v := Pi.basisFun ℝ ι
  have hc : c ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  obtain ⟨⟨Y⟩,raw,γ,hγ,imp⟩ := free_measured Q C h mom W v X hc hm I V hn q kill hx span
  have endpt := Y.endpoint W.H v W.substitution marks raw off hγ imp
  intro k j
  apply (power_on_letter C W v X hc j).mp
  simpa only [ray,cost_one,travel_one] using! endpt k j

end QINilpotent.PaperI.Powers
