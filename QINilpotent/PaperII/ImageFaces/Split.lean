module

public import QINilpotent.PaperII.ImageFaces.Double
public import QINilpotent.PaperII.SymbolLossDescent.Theorem
public import QINilpotent.PaperII.ShortTop.Absolute
public import QINilpotent.PaperII.AuditWalls.Short

/-! Paper II §22. The marked diagrams are shared with the first proof. Here proper faces and the loss of a relation replace the volume argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}

variable {γ : T →ₗ[ℝ] ℝ}

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    (f : Frame (fullGroup H.horizontal) Y μ x)
    (p : properFaces e i (fullGroup H.horizontal) Y μ x)
    (r : Short.Context H vol B)
include r

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [BorelSpace G] [vol.IsHaarMeasure] in
theorem reduced (g : Generated (fullGroup H.horizontal) Y μ) (k : finrank ℝ (hSpace T μ) = 1) :
    Reduction.Reduced H vol B :=
  ⟨r.polar,r.first,r.third,r.normal,r.irreducible,Short.simple g k,r.noncompact⟩

include f p in
theorem no_split : False := by
  have t := reduced r f.toGenerated f.line
  have : WallFacts t := secondWalls r t
  have bad : ¬ globalAffinity D := CompactCase.failure r.normal
  have q := Short.quadratic_of_first f.toSummit (fun _ a _ m => f.first_relation t a m)
  have d : Descent.{w} H Y μ := descent f.toGenerated f.line bad
  cases f.five_diagrams t with
  | adjoint a b l n u =>
    have h := f.mark_one t a l
    have k := f.mark_one t b n
    have z := Both.whole ⟨f,a,b,u,h,k⟩ p
    exact Pair.adjoint_a d q ⟨f,a,b,z,u,h,k⟩
  | spin s k => exact no_spin f p d q s k
  | primitive s k => exact no_primitive f p d q s k
  | @short α β s k =>
    have n : α ≠ β := distinct k.short.1 (k.bond.negative (by decide) (ne_of_positive k.short.1))
    exact Seven.short_g (descent f.toGenerated f.line bad) q
      ⟨f,k.short,k.long,k.whole,k.bond,s.value,s.inactive k.long n.symm⟩
  | @long α β s k =>
    have n : α ≠ β := distinct k.short.1 (k.bond.negative (by decide) (ne_of_positive k.short.1))
    exact Pair.adjoint_g d q ⟨f,k.short,k.long,k.whole,k.bond,s.inactive k.short n,s.value⟩

end QINilpotent.PaperII.Images
