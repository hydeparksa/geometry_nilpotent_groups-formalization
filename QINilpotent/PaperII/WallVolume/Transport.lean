module

public import QINilpotent.PaperII.WallVolume.Sign

/-! The root stabiliser preserves wall words of given degree and loss. -/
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
    {U R₀ : V →L[ℝ] V}

namespace Member

theorem letter (m : Member M Y α X) (g : Generated M Y μ)
    (h : x ∈ hSpace T (μ - (k:ℝ) • α)) :
    X x ∈ hSpace T (μ - (k:ℝ) • α) := by
  have t := m.normal.horizontal h
  have eq : m.normal.twist (μ - (k:ℝ) • α) = μ - (k:ℝ) • α :=
    congrArg₂ (· - ·) (FaceOrbit.fixes g m.chamber) (congrArg ((k:ℝ) • ·) m.root)
  rwa [eq] at t

theorem lift (m : Member (fullGroup H.horizontal) Y α X) :
    Lift e i X (extend H X).toLinearMap :=
  extend_lift H (subset_closure m.full)

theorem first (m : Member (fullGroup H.horizontal) Y α X) (x : V) :
    extend H X (i x) = i (X x) := m.lift.first x

theorem ad (m : Member (fullGroup H.horizontal) Y α X) (x : V) (u : L) :
    extend H X (e.ad (i x) u) = e.ad (i (X x)) (extend H X u) := m.lift.generator x u

theorem word (m : Member (fullGroup H.horizontal) Y α X)
    (g : Generated (fullGroup H.horizontal) Y μ) (h : WallWord e i μ α n k u) :
    WallWord e i μ α n k (extend H X u) := by
  induction h with
  | first hx => rw [m.first]; exact .first (m.letter g hx)
  | more hx _ ih => rw [m.ad]; exact .more (m.letter g hx) ih

theorem maps (m : Member (fullGroup H.horizontal) Y α X) (d : Setting H Y μ α θ)
    (S : Set ℝ) : ∀ u ∈ Submodule.span ℝ (selected e i μ α θ S),
      extend H X u ∈ Submodule.span ℝ (selected e i μ α θ S) := by
  let R := Submodule.span ℝ (selected e i μ α θ S)
  suffices R ≤ R.comap (extend H X).toLinearMap from fun _ hu => this hu
  apply Submodule.span_le.mpr
  rintro u ⟨n,k,h,hS⟩
  exact Submodule.subset_span ⟨n,k,m.word d.toGenerated h,hS⟩

theorem positive (m : Member (fullGroup H.horizontal) Y α X) (d : Setting H Y μ α θ) :
    ∀ u ∈ positivePart H μ α θ, extend H X u ∈ positivePart H μ α θ := by
  rw [positive_span d]
  exact m.maps d _

theorem neutral (m : Member (fullGroup H.horizontal) Y α X) (d : Setting H Y μ α θ) :
    ∀ u ∈ zeroPart H μ α θ, extend H X u ∈ zeroPart H μ α θ := by
  rw [neutral_span d]
  exact m.maps d _

end Member

end QINilpotent.PaperII.WallVolume
