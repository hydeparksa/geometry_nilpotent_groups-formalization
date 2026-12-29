module

public import QINilpotent.PaperI.PowerList.Physical

/-! Collect the already proved size estimates for inner rows, including both strict powers furnished by the residual construction. -/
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

variable {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))

structure Bounds (C : CentralFiltration e c) (J K : Subgroup G) (D E : Submodule ℝ U)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop where
  length : ∀ l, Length J (w l)
  rows : RowSize J w
  raw : ∀ l X, RayPower e (w l) X 1
  first : ModGain J w D
  second : ModGain K w E

include C h mom D in
theorem inner_bounds :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let b := h.firstMap D C I hn
      let F₀ := residual S θ V C b
      Bounds C (b.D C) (b.DOver V C (chain F₀ 1)) (chain F₀ 1) (chain F₀ 2)
        (fun l => errorSize V l e S θ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b F₀
  obtain ⟨B,hB⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have hm := Cocycle.eta_moments D mom V.p
  let P := h.acts.spatial
  have rows := error_rows h.stationary C.smooth mc hn V R h.strong C b P hm
  refine ⟨fun l => error_length h.stationary C.smooth mc hn V hB R h.strong C b P l hm,
    rows,fun l X => scalar_ray P h.strong (α := (eta V.p θ).flip l) (fun x => hm x l) X,
    ?_,?_⟩
  · rw [chain_succ,chain_zero]
    unfold F₀
    rw [residual_top]
    exact rows.remaining_gain
  · have le : b.DOver V C (chain F₀ 1) ≤ b.D C := fun _ hg => hg.1
    rw [chain_succ]
    exact (rows.restrict le).remaining_gain

end QINilpotent.PaperI.Powers
