module

public import QINilpotent.PaperII.ShortCells.Sector

/-! Removing the sign on the highest line. In even Carnot degree its based stabiliser and the full chamber group have the same fixed vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)

include d in
theorem chamber (a : X ∈ operators (Mstar (fullGroup H.horizontal) Y)) :
    Member (fullGroup H.horizontal) Y α X := ⟨a,d.fixes a⟩

include d in
theorem normalise (p : Summit (fullGroup H.horizontal) Y μ x)
    (a : X ∈ operators (Mstar (fullGroup H.horizontal) Y)) :
    Based (fullGroup H.horizontal) Y μ α X ∨ Based (fullGroup H.horizontal) Y μ α (-X) := by
  rcases p.sign a with e|e
  · exact .inl (p.based (d.chamber a) e)
  exact .inr (p.based (d.chamber a).neg (by rw [neg_apply,e,neg_neg]))

include d in
theorem based_line (p : Summit (fullGroup H.horizontal) Y μ x) (even : Even (j+1))
    (w : u ∈ stratum e i j) (n : u ≠ 0) (e : axis H α u = Real.exp t • u)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    Line H Y α (j+1) t u := by
  refine ⟨n,fun r h => H.weight w h,e,fun X a => ?_⟩
  rcases d.normalise p a with h|h
  · exact b _ h
  have neg := extend_eq (Face.negation H)
  change extend H (-1) = _ at neg
  have g := b _ h
  rw [← mul_neg_one X,extend_mul H (d.chamber a).full (Member.minus_one H Y α).full,neg,
    mul_apply_eq_comp,Face.signed_layer H _ w,even.neg_one_pow,one_smul] at g
  exact g


end Parameters

end QINilpotent.PaperII.Short
