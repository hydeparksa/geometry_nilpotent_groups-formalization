module

public import QINilpotent.PaperI.PowerPhysical.Windows

/-! The endpoint estimates for any full physical list with homogeneous markings and any allowable free cover. -/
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

variable {P ι U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {k : ℕ} (W : Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
variable {κ : Type*} [Fintype κ] [FiniteDimensional ℝ Z]
    [MeasurableSpace W.L] [BorelSpace W.L] [MeasurableSpace W.G] [BorelSpace W.G]
    (ν : Measure W.G) [IsHaarMeasure ν] {σ : DyadicLaw W.G} (w : ι → ℚ)
    (list : Letters σ W.e (fun j => W.i (v j)) (fun j => (w j:ℝ) + 1/2))

include Q C h mom lc lm list in
theorem physical_squares :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0)
      (f : Flag.Frame (tensor V q) κ)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X))
      (_marks : Marks f ((V.p.comp (avg θ)) ∘ X) w),
    let F₀ := residual S θ V C (h.firstMap D C I hn)
    TwoSlow (tensor V q) (chain F₀ 1) →
    ListSquares e S X w (⇑(eta V.p θ).flip) f W.e (W.hom C lc (v.constr ℝ X)) σ ν := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q kill f hx span marks F₀ off
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology W.G := W.e.exp.symm.secondCountableTopology
  have hν := haar_log W.e W.D ν W.H.smooth
  have := haar_right W.e W.D ν W.H.smooth
  have := haar_inv W.e W.D ν W.H.smooth
  obtain ⟨⟨Y⟩,raw,γ,hγ,imp⟩ := free_measured Q C h mom W v X lc lm I V hn q kill hx span
  exact Y.squares h.strong (W.cont _ _ _) hν W.H W.substitution v (W.letter C lc v X)
    marks raw off hγ imp list

end QINilpotent.PaperI.Powers
