module

public import QINilpotent.PaperII.ShortCoupling.Theorem
public import QINilpotent.PaperII.ShortCubic.Theorem
public import QINilpotent.PaperII.DoubleWall.Mark

/-! The two rank-one cases now have the same residual range. The lower bound in the doubled case comes from the long string, while the value four is excluded by the trace algebra. -/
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


theorem large_even (d : Context (fullGroup H.horizontal) Y μ α x)
    (loss : SymbolLoss.Descent.{u} H Y μ) (small : SymbolLoss.Descent.{0} H Y μ)
    (f : H.tensor.first = ⊥) (n : ∃ a b c, H.tensor.T a b c ≠ 0)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    ∃ k : ℕ, 3 ≤ k ∧ μ (coroot α) = 2 * k := by
  by_cases r : Strings.Reduced (fullGroup H.horizontal) α
  · exact Short.large_even d.toSummit d.single r small f n bad
  have b : DoubleWall.Pair (fullGroup H.horizontal) Y α :=
    ⟨d.toChamber,d.pos,by rw [LinearMap.add_apply]; exact add_pos d.pos.1 d.pos.1,not_not.mp r⟩
  have a := b.mark_ge_four d.toGenerated d.active d.line
  have t : 4 < μ (coroot α) := a.lt_of_ne (fun h => d.four_forbidden h.symm loss
    (Short.short_quadratic d.toSummit d.single bad (by linarith)))
  obtain ⟨k,w⟩ := b.mark_even d.toGenerated
  have l : 2 < k := by exact_mod_cast (show (2:ℝ) < k by linarith)
  exact ⟨k,l,w⟩

end Context

end QINilpotent.PaperII.Spherical
