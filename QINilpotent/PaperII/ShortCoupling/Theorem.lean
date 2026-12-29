module

public import QINilpotent.PaperII.ShortCoupling.Checks
public import QINilpotent.PaperII.Spherical.Reversal

/-! Paper II §24, the exceptional weight. The real trace algebra is a target for the quadratic criterion, but no nonzero central element can commute with its horizontal copy. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

universe u
variable {G L : Type*} {V : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}

open SymbolLoss
namespace Context

theorem four_forbidden (d : Context (fullGroup H.horizontal) Y μ α x)
    (q : μ (coroot α) = 4) (loss : SymbolLoss.Descent.{u} H Y μ)
    (rel : SymbolLoss.Quadratic H Y μ) : False := by
  obtain ⟨J,g,_⟩ := d.reversal (k := 2) (by norm_num [q])
  let M := fullGroup H.horizontal
  let _ := Coupling.ring g d q
  let _ := Coupling.algebra g d q
  let f := LinearMap.inr ℝ (derived (alg M)) V
  have act (X) (m : X ∈ derived (alg M)) :
      Acts f X (LieAlgebra.ad ℝ (Coupling.Space M) (⟨X,m⟩,0)) :=
    ⟨fun a b => Coupling.leibniz g d q (⟨X,m⟩,0) a b,fun v => Coupling.left d.closed g m v⟩
  have target : Target H f :=
    ⟨fun X m => ⟨_,act X m⟩,fun a p =>
      Coupling.fixed g d a (fun X m => p X m _ (act X m))⟩
  have t := loss.quadratic rel target
    (fun _ m _ b _ c => Coupling.simple g d q m b c)
  have n : f x ≠ 0 := fun h => d.nonzero (congrArg Prod.snd h)
  obtain ⟨a,m,b⟩ := Images.central_element H t n
  exact m (Coupling.central g d a b)

end Context

end QINilpotent.PaperII.Spherical
