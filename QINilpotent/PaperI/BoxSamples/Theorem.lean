module

public import QINilpotent.PaperI.BoxSamples.Models

/-! Paper I §8, equation (fixedt) on the good sets, with room for an additional centre in the free group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left
variable {P Q} (Φ : Identification P Q)
    {U : Submodule ℝ (Q.Layer 0)}
    {X W Z : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ExpChart X W} {i : U →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    {S : Stratified a δ i n} (E : Extension S ((graded Q).stratified.leaf U) Z)
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
    {I : Type*}

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q₂ : W →ₗ[ℝ] Y} {π : Q.Layer 0 →ₗ[ℝ] U} {κ ε : ℝ}
variable (A : GoodSets μ (Passing S e (ordinary F (Q.project 0)) ρ U.subtype π q₂ E.third κ ε))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω)) (hp : 0 < κ) (he : 0 < ε)
variable {D₀ : Set G} (hD : IsCompact D₀)
    {ι : Type*} [Fintype ι] (f : Flag.Frame E.stratified.tensor ι)

include mark b b₁ cpt r₁ qi hp he hD

theorem GoodSets.fixed {d₀ : ℝ} (gap : Gap f d₀) (T : Substitution S)
    {Q₀ : Set X} (hQ : IsCompact Q₀) (hgen : ∀ i, S.horizontal.lift (f.e i) ∈ Q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ H₀ : ℝ in atTop,
      ∀ ω ∈ A.good H₀, ∀ y, BaseRange D₀ H₀ y → ∀ r : ℝ, H₀ ≤ r → r ≤ H₀^2 →
      ∀ x : X, dist 1 x ≤ H₀^4 → ∀ w ∈ Q₀,
        ‖(A.family hc reg D₀).error f T (ω,y) x r t w‖ ≤ C * t^(-d₀) := by
  obtain ⟨C,hC,h⟩ := GoodSets.models Φ E hc mark A reg b b₁ cpt r₁ qi hp he hD f
  obtain ⟨L,hL,h'⟩ := Family.fixed T hQ h hC gap hgen
  refine ⟨L,hL,fun t ht => ?_⟩
  filter_upwards [h' t ht] with H₀ hh ω hω y hy r hr hr' x hx
  exact hh (ω,y) _ _ ⟨⟨hω,hy⟩,hr,hr',hx⟩

end QINilpotent.PaperI.Geometry
