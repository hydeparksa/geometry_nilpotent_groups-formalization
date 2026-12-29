module

public import QINilpotent.PaperI.PowerReturn.Whole

/-! Passing to a scalar row can only enlarge the common kernel. Separate the third piece by all such rows. -/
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
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

include Q C h mom in
theorem two_slow :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Piece (third I) (fourth I) Z),
    let F₀ := residual S θ V C (h.firstMap D C I hn)
    let T := tensor V q.p
    Vanishes T ⊤ (chain F₀ 1) (chain F₀ 1) → chain F₀ 2 ≤ T.common →
    TwoSlow T (chain F₀ 1) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q F₀ T last common
  let b := h.firstMap D C I hn
  have he : chain F₀ 1 = remaining (b.D C) (fun l => errorSize V l e S θ) := by
    rw [chain_succ,chain_zero]
    exact residual_top V C b
  rw [he]
  refine two_slow_of_gain T (he ▸ last) ?_
  intro y hy x l
  let p := l.comp q.p
  have kill : ∀ z ∈ fourth I, p z = 0 :=
    fun z hz => (congrArg l (q.kill _ hz)).trans (map_zero _)
  have last' : Vanishes (tensor V p) ⊤ (chain F₀ 1) (chain F₀ 1) :=
    fun a ha b hb c hc => (congrArg l (last a ha b hb c hc)).trans (map_zero _)
  have common' : chain F₀ 2 ≤ (tensor V p).common :=
    fun _ hz a b => (congrArg l (T.mem_common.mp (common hz) a b)).trans (map_zero _)
  exact whole_gain Q C h mom I V hn p kill last' common' y (he.symm ▸ hy) x

end QINilpotent.PaperI.Powers
