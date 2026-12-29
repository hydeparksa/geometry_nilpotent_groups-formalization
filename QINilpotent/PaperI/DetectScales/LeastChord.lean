module

public import QINilpotent.PaperI.DetectScales.Doubling

/-! For a non-zero tensor a single non-zero scalar coordinate enjoys a uniform power saving along every marked horizontal ray. -/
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
variable [IsProbabilityMeasure μ] (T : Substitution S) (hk : κ ≤ 1/5)
include T hc reg mark b b₁ cpt r₁ qi hp he hk A

theorem GoodSets.some_chord (nz : E.stratified.tensor.T ≠ 0) :
    ∃ l : Dual ℝ U, l ≠ 0 ∧ ∀ v : U, ChordSmall μ (fun r ω =>
      l (π (ordinary F (Q.project 0) ω
        (e.exp (r • e.exp.symm (ρ (S.horizontal.lift v))))))) := by
  obtain ⟨f⟩ := Flag.frame E.stratified.tensor
  obtain ⟨j,hw⟩ := least_weight f nz
  obtain ⟨d₀,gap⟩ := gap_exists f
  let σ := min d₀ (ε/4)
  have hs : 0 < σ := lt_min gap.pos (by positivity)
  have hd : σ ≤ d₀ := min_le_left _ _
  have save : κ * σ < ε/2 :=
    (mul_le_mul hk (min_le_right _ _) hs.le (by norm_num)).trans_lt (by linarith)
  refine ⟨f.e.coord j,?_,fun v => ?_⟩
  · intro h
    have := LinearMap.congr_fun h (f.e j)
    simp [Basis.coord_apply] at this
  · obtain ⟨B,hB,mostly⟩ := A.compare Φ E hc mark reg b b₁ cpt r₁ qi hp he f gap T hs hd hk save hw v
    obtain ⟨C,hC,all⟩ := reg.ray_bound ((f.e.coord j).comp π) (e.exp.symm (ρ (S.horizontal.lift v)))
    refine A.chord_small hC hB (by unfold chordGain; positivity : 0 < chordGain κ σ) all ?_
    have eq (r : ℝ) : ρ (S.horizontal.lift (r • v)) =
        e.exp (r • e.exp.symm (ρ (S.horizontal.lift v))) := by
      rw [Horizontal.lift,map_smul,a.map_line e ρ hc]
      rfl
    simp_rw [eq] at mostly
    exact mostly

end QINilpotent.PaperI.Geometry
