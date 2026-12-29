module

public import QINilpotent.PaperII.WallVolume.Pile

/-! The positive test from a neutral cycle with the required transformation law. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {C : Chain L n}

structure Member (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (α : T →ₗ[ℝ] ℝ) (X : V →L[ℝ] V) : Prop where
  chamber : X ∈ operators (Mstar M Y)
  root : (mem_Mstar.mp chamber).1.twist α = α

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem exact_relation {B : Chain L n} (S : Submodule ℝ (Chain L n))
    (h : B = r • C) : B + (-r) • C ∈ S := by
  rw [h,← add_smul,add_neg_cancel,zero_smul]
  exact S.zero_mem

theorem Volume.test (b : Volume H μ α θ) (d : Setting H Y μ α θ) (cut : 1 < θ)
    (hc : C ∈ cyclesOn H (zeroPart H μ α θ) n) (nz : C ∉ boundsOn H (zeroPart H μ α θ) n)
    (cw : chainWeight e D j C) (lk : (j:ℝ) * θ = (k:ℝ))
    (fix : ∀ X, Member (fullGroup H.horizontal) Y α X →
      pushChain (extend H X) _ (pile n b.vectors C) = pile n b.vectors C) :
    positiveTest H (fullGroup H.horizontal) := by
  apply d.test (b.resolution d) (C := pile n b.vectors C) (j := b.degree+j) (k := b.loss+k)
  refine ⟨Nat.add_pos_right _ (b.nonempty d), b.cycle d hc,b.live d hc nz,?_,?_,
    exact_relation _ (b.maximal d hc),?_,Nat.add_pos_left (b.loss_pos d cut) _⟩
  · intro X h a
    exact exact_relation _ ((fix X ⟨h,a⟩).trans (one_smul ℝ _).symm)
  · intro r hr
    exact exact_relation _ (ContinuousLinearMap.ext (b.weight cw r hr))
  · rw [b.weight_sum]
    push_cast
    linarith

end QINilpotent.PaperII.WallVolume
