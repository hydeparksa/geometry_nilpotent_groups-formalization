module

public import QINilpotent.PaperII.WallLine.Involution

/-! A compact wall stabiliser element without a non-zero fixed
vector on the generated algebra forces the wall to commute. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {A B P Q : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
open Stratified

theorem Data.free (d : Data (fullGroup H.horizontal) Y μ α)
    (a : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) (piece μ {α})))
    (f : Envelope.Free H (piece μ {α}) A) : Path.Commutes e i (piece μ {α}) := by
  obtain ⟨X,u⟩ := unit_exists d.node.1
  obtain ⟨B,b,t,p⟩ := d.directed a
  have j := operators_mul (principal_sub _ b) a
  obtain ⟨v,w⟩ := d.direction j t p
  obtain ⟨C,c,k,r⟩ := d.adjust u (d.rotate t w u)
  have g := principal_mul c b
  rw [← rot_mul,← mul_assoc] at r
  rcases r with r|⟨r,l⟩
  · have z := (f.vanish a).move g
    rw [← mul_assoc] at z
    exact d.test (operators_mul (principal_sub _ g) a) u r z
  have thin : Thin (fullGroup H.horizontal) Y μ α X := ⟨d,u,l⟩
  have top : C*B*A ∈ preserving (hSpace T μ) := by
    have o := (member.mp (principal_sub _ c)).1
    rw [mul_assoc]
    intro x h
    have m := t.horizontal h
    rw [v] at m
    have n := (k.normal o).horizontal m
    rwa [k.trivial o] at n
  exact free_involution a f (fun _ m => thin.involution a g top r m)

theorem Data.fixed (d : Data (fullGroup H.horizontal) Y μ α)
    (h : ¬Path.Commutes e i (piece μ {α}))
    (a : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) (piece μ {α}))) :
    ∃ v ∈ leafSpace e i (piece μ {α}), Retract.extend H A v = v ∧ v ≠ 0 := by
  by_contra! n
  exact h (d.free a n)

end QINilpotent.PaperII.WallLine
