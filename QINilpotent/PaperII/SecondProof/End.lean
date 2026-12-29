module

public import QINilpotent.PaperII.LargeCycle.Theorem
public import QINilpotent.PaperII.ImageFaces.Split
public import QINilpotent.PaperII.ShortSplit.Theorem
public import QINilpotent.PaperII.ShortTop.Line

/-! The second proof of Paper II. Proper faces and the loss of relations exclude a minimal counterexample. -/
@[expose] public section
namespace QINilpotent.PaperII.SecondProof
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open MeasureTheory Measure

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X J : V →L[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

theorem faces (r : Short.Context H vol B) (h : Summit (fullGroup H.horizontal) Y μ x) :
    properFaces e i (fullGroup H.horizontal) Y μ x := by
  intro J j a p
  obtain ⟨m,u⟩ := r.face h.toGenerated h.line j a p
  exact ⟨m,fun w => (u w).2 x h.top h.nonzero⟩

theorem no_counterexample (r : Short.Context H vol B) : False := by
  obtain ⟨T,Y,μ,g,t,s⟩ := r.data
  have l := r.line g t s
  obtain ⟨x,h⟩ := Higher.summit_exists g l
  by_cases rank : (nodes (fullGroup H.horizontal) Y).Nontrivial
  · exact Images.no_split (r.frame h t s rank) (faces r h) r
  have red := Images.reduced r g l
  obtain ⟨α,m⟩ := Higher.some_node red h
  have e : nodes (fullGroup H.horizontal) Y = {α} :=
    Set.Subset.antisymm (fun ⦃β⦄ b => Set.mem_singleton_iff.mpr
      (by by_contra v; exact rank ⟨β,b,α,m,v⟩)) (singleton_subset_iff.mpr m)
  have f := CompactCase.failure r.normal
  exact LargeMatrix.rank_one ⟨h,e⟩ (descent g l f) (descent g l f)
    r.first r.third (Higher.no_test red)

theorem no_minimal (M : MinimalCase c) : False := by
  obtain ⟨_,_,r⟩ := Short.minimal M
  exact no_counterexample r

end QINilpotent.PaperII.SecondProof
