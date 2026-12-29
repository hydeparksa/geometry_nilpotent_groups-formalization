module

public import QINilpotent.PaperI.PowerPhysical.Quotient

/-! Paper I §9, th:powers. The alphabet of the full list may contain additional homogeneous letters and repeated markings. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
include h C mom reg b₀ b₁ cpt r₁ qi
variable (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one
variable {κ : Type*} [Fintype κ] [FiniteDimensional ℝ Z]

theorem th_powers :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0)
      (f : Flag.Frame (tensor V q) κ),
    let b := h.firstMap D C I hn
    GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
      (fun l => errorSize V l e S θ) (b.D C) (b.DOver V C (tensor V q).first) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q kill f
  exact physical_powers Q C h mom I V hn q kill f
    (two_slow_measurement D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q kill)

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {k : ℕ} (W : Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)
    [MeasurableSpace W.L] [BorelSpace W.L] [MeasurableSpace W.G] [BorelSpace W.G]
    (ν : Measure W.G) [IsHaarMeasure ν] {σ : DyadicLaw W.G} (w : ι → ℚ)
    (list : Letters σ W.e (fun j => W.i (v j)) (fun j => (w j:ℝ) + 1/2))

include lm list in
theorem th_powers_squares :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0)
      (f : Flag.Frame (tensor V q) κ)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X))
      (_marks : Marks f ((V.p.comp (avg θ)) ∘ X) w),
    ListSquares e S X w (⇑(eta V.p θ).flip) f W.e (W.hom C lc (v.constr ℝ X)) σ ν := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q kill f hx span marks
  exact physical_squares Q C h mom W v X lc lm ν w list I V hn q kill f hx span marks
    (two_slow_measurement D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q kill)

end QINilpotent.PaperI.Powers
