module

public import QINilpotent.PaperI.BoxSamples.Family

/-! Apply the lift and qualitative classification to all ordinary limits of the original good samples. -/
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

theorem GoodSets.models :
    ∃ C : ℝ, 0 ≤ C ∧ (A.family hc reg D₀).models f S C := by
  obtain ⟨L,J,lift⟩ := GoodSets.liftcone (I := ℕ) Φ E hc mark A reg b b₁ cpt r₁ qi hp he
  obtain ⟨C,hC,model⟩ := uniform_models E.stratified f S E.project_graded L
  refine ⟨C,hC,?_⟩
  intro l _ H₀ r z y g large h lim
  have hv : ∀ᶠ n in l, H₀ n ≤ r n ∧ r n ≤ (H₀ n)^2 ∧ (z n).1 ∈ A.good (H₀ n) ∧
      ‖e.exp.symm ((z n).2 * ρ (y n))‖ ≤ H₀ n^(A.n (H₀ n)+4) := by
    filter_upwards [h,large.eventually (A.in_range P hc reg hD)] with n hn hm
    exact hm _ _ _ hn
  simp only [Family.ordinary,GoodSets.centre] at lim
  obtain ⟨V,ho,hV,hi,eq⟩ := lift large hv lim
  exact model V ho hV hi eq

end QINilpotent.PaperI.Geometry
