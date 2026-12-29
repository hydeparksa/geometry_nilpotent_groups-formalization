module

public import QINilpotent.PaperII.SymplecticAction.Weights

/-! The invariant four-cycle and the seven-dimensional volume have even Carnot degrees four and eight. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include d r₀

omit d r₀ in
def doubleLoss (α β γ : T →ₗ[ℝ] ℝ) := returnLoss α β γ + returnLoss α β γ

theorem abelian (t : Path.Commutes e i (piece μ {α,β,γ})) :
    SimpleCycle H Y μ {α,β,γ} 4 (doubleLoss α β γ)
      (Bivector.four (i ∘ vectors x P Q R)) where
  cycle := (Bivector.four_live H d.independent d.in_piece t).1
  live := (Bivector.four_live H d.independent d.in_piece t).2
  degree r p := by
    rw [Bivector.Carries.four_action (d.scalar p).1,← pow_mul]
  eigen Z := by
    rw [Bivector.Carries.four_action (d.torus Z).1,← Real.exp_natCast_mul]
    congr 2
    norm_num [pairWeight,doubleLoss]; ring
  highest δ h := by
    obtain ⟨X,l,g⟩ := d.raisings (d.brackets r₀).2.2.2 _ h
    exact ⟨X,l,fun t => by rw [Bivector.Carries.four_action (g t).1,one_pow,one_smul]⟩

theorem heisenberg (t : centre e i x P Q R ≠ 0) :
    SimpleCycle H Y μ {α,β,γ} 8 (doubleLoss α β γ + doubleLoss α β γ)
      (Bivector.seven (i ∘ vectors x P Q R) (centre e i x P Q R)) := by
  obtain ⟨b,c⟩ := d.layers r₀
  obtain ⟨l,v⟩ := Bivector.seven_live H d.independent d.in_piece d.rank b c d.central t
  refine ⟨l,v,?_,?_,?_⟩
  · intro r p
    rw [Bivector.Carries.seven_action (d.scalar p).1 (d.scalar p).2,← pow_mul]
  · intro Z
    rw [Bivector.Carries.seven_action (d.torus Z).1 (d.torus Z).2,← Real.exp_natCast_mul]
    congr 2
    norm_num [pairWeight,doubleLoss]; ring
  intro δ h
  obtain ⟨X,u,g⟩ := d.raisings (d.brackets r₀).2.2.2 _ h
  exact ⟨X,u,fun t => by rw [Bivector.Carries.seven_action (g t).1 (by rw [(g t).2,one_smul]),one_pow,one_smul]⟩

end Six

end QINilpotent.PaperII.Higher
