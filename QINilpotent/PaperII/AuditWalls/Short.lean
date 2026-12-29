module

public import QINilpotent.PaperII.AuditWalls.Input
public import QINilpotent.PaperII.ShortMarks.Theorem

/-! Section 22. If a marked node were fixed, its complementary face would be
wide. A second marked node in the face would then force an inactive node
outside it. Thus the proper-face argument supplies all the shared inputs. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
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

theorem secondWalls (r : Short.Context H vol B) (r₀ : Reduction.Reduced H vol B) :
    WallFacts r₀ where
  mark f a m := by
    have h := r.marks f.toGenerated f.line (f.plural.exists_ne _) a m
    exact ⟨h.1,h.2.2.2⟩
  moving := by
    intro T Y μ α β x f a m b l n
    by_contra! fixed
    let J := nodes (fullGroup H.horizontal) Y \ {α}
    have j : J ⊆ nodes (fullGroup H.horizontal) Y := sdiff_subset
    have p := Propagation.proper f.toGenerated a m j (fun h => h.2 rfl)
    have w : Wide (fullGroup H.horizontal) Y μ J := by
      intro A k I h
      have u : I ⊆ J := by
        rintro _ ⟨γ,t,rfl⟩
        refine ⟨FaceOrbit.node f.toChamber k t.1,fun v => t.2 ?_⟩
        have g := (mem_Mstar.mp k).1
        change g.twist γ = α at v
        have u := congrArg g.adjoint.twist (v.trans (fixed A k).symm)
        change g.adjoint.twist (g.twist γ) = g.adjoint.twist (g.twist α) at u
        rwa [g.cancel_twist,g.cancel_twist] at u
      apply (h _).elim
      symm
      apply Submodule.eq_of_le_of_finrank_le (piece_mono u)
      have t : push A (piece μ J) = piece μ I := FaceOrbit.translate f.toGenerated k J
      rw [← t,push_finrank k]
    obtain ⟨γ,c,h,z⟩ :=
      ((r.face f.toGenerated f.line j ⟨β,⟨b,n⟩,l⟩ p).2 w).1
    exact h ⟨c,fun e => z (mem_singleton_iff.mp e ▸ m)⟩
  support f j t a w :=
    ((r.face f.toGenerated f.line j a (t.proper r.third)).2 w).2 _ f.top f.nonzero

end QINilpotent.PaperII.Higher
