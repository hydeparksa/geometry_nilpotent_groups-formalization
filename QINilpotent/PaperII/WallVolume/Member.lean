module

public import QINilpotent.PaperII.WallVolume.Criterion

/-! The chamber subgroup fixing the wall root. -/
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

theorem normal (a : Member M Y α X) : Normalises M T X := (mem_Mstar.mp a.chamber).1

theorem full (a : Member M Y α X) : X ∈ operators M :=
  (mem_K.mp a.normal.orthogonal).1

theorem mul (a : Member M Y α X) (b : Member M Y α U) : Member M Y α (X*U) := by
  have m := operators_mul a.chamber b.chamber
  refine ⟨m,?_⟩
  have e : (mem_Mstar.mp m).1.twist α = a.normal.twist (b.normal.twist α) := by
    apply LinearMap.ext
    intro W
    change α ⟨rot ((X * U)†) W.val,_⟩ = α ⟨rot (U†) (rot (X†) W.val),_⟩
    congr 2
    rw [adj_mul,rot_mul]
  exact e.trans ((congrArg a.normal.twist b.root).trans a.root)

theorem adj (a : Member M Y α X) : Member M Y α (X†) :=
  ⟨adj_Mstar a.chamber,(congrArg a.normal.adjoint.twist a.root.symm).trans
    (a.normal.cancel_twist α)⟩

theorem connected (c : ClosedGroup M) (b : X ∈ DoubleWall.connected M T) :
    Member M Y α X := by
  obtain ⟨k,g⟩ := connected_mem b
  exact ⟨connected_chamber c Y b,g.trivial k α⟩

theorem minus_one (H : Stratified e D i c) (Y : T) (α : T →ₗ[ℝ] ℝ) :
    Member (fullGroup H.horizontal) Y α (-1) := by
  have h : (-1 : V →L[ℝ] V) ∈ operators (K (fullGroup H.horizontal)) :=
    mem_operators.mpr (Face.negation_mem H)
  have f (X : V →L[ℝ] V) : rot (-1) X = X := by
    rw [rot_eq,map_neg,show (1 : V →L[ℝ] V)† = 1 from star_one _,
      neg_mul,neg_mul_neg,one_mul,mul_one]
  have z : WallLine.fixesT T (-1) := fun _ => f _
  exact ⟨mem_Mstar.mpr ⟨z.normal h,fun X hx => by rwa [f]⟩,z.trivial h α⟩

theorem neg (a : Member (fullGroup H.horizontal) Y α X) :
    Member (fullGroup H.horizontal) Y α (-X) := by
  rw [← neg_one_mul X]
  exact (minus_one H Y α).mul a

end Member

end QINilpotent.PaperII.WallVolume
