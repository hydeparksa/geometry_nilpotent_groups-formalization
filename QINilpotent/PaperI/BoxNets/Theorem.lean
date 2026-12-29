module

public import QINilpotent.PaperI.BoxNets.Gain

/-! Paper I §8, pr:boxes. The prescribed compact set may be arbitrary. The block approximation is the same at every point of that set. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Variation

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
    {d₀ σ : ℝ} (gap : Gap f d₀) (T : Substitution S)
    (hs : 0 < σ) (hd : σ ≤ d₀) (hk : κ ≤ 1/5) (save : κ*σ < ε/2)
include hc reg mark b b₁ cpt r₁ qi hp he hD gap hs hd hk save

theorem GoodSets.pr_boxes {Q₀ : Set X} (hQ : IsCompact Q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H₀ in atTop, ∀ ω ∈ A.good H₀, ∀ y, BaseRange D₀ H₀ y →
      ∀ m : ℕ, ∀ r : ℝ, BoxRange κ H₀ (aspectAt m) r 0 →
      ∃ L : U →ₗ[ℝ] U, IsBlock f L ∧ ∀ w ∈ Q₀,
        ‖stretch f r⁻¹ (aspectAt m)⁻¹ (clean f
          (movedFirst (ordinary F (Q.project 0)) ρ π ω y (boxAction f T r (aspectAt m) w))) -
          L (S.horizontal.p w)‖ ≤ C * aspectAt m^(-σ) := by
  obtain ⟨Q₁,q,sub⟩ := box_exists f T hQ
  obtain ⟨C,hC,est⟩ := GoodSets.box_gain Φ E hc mark A reg b b₁ cpt r₁ qi hp he hD f gap T
    hs hd hk save q
  let M₀ := A.family hc reg D₀
  refine ⟨C,hC,?_⟩
  filter_upwards [est] with H₀ h ω hω y hy m r hr
  have hr' : BoxRange κ H₀ (aspectAt m) r (dist (1:X) 1) := by rwa [dist_self]
  refine ⟨_,M₀.slope_block f T (ω,y) 1 r (aspectAt m),fun w hw => ?_⟩
  have g := h (ω,y) ⟨hω,hy⟩ m 1 r hr' w (sub hw)
  change ‖M₀.box f T (ω,y) 1 r (aspectAt m) w -
    M₀.slope f T (ω,y) 1 r (aspectAt m) (S.horizontal.p w)‖ ≤ _ at g
  rw [M₀.box_eq f T _ _ hr.rpos,A.centre hc reg,map_one,mul_one] at g
  exact g

end QINilpotent.PaperI.Geometry
