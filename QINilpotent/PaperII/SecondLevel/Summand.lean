module

public import QINilpotent.PaperII.SecondLevel.Obstruction

/-! Raising a summand of the second contraction. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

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
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

theorem trace_crossed (z : d.column x 1 = 0) (b : OrthonormalBasis I ℝ U) (v : U) :
    e.ad (i x) (i (d.lower v (d.shell b x))) = -e.ad (i (d.lower v x)) (i (d.shell b x)) :=
  eq_neg_of_add_eq_zero_right (d.differentiate (d.member v).1 (d.trace_commute z b))

theorem diagonal_crossed (z : d.column x 1 = 0) (u v : U) :
    e.ad (i (d.lower v x)) (i (d.lower v (d.lower u x))) =
      e.ad (i (d.lower u x)) (i (d.lower v (d.lower v x))) := by
  have t := d.differentiate (d.member v).1 (d.first_commute z v u)
  rw [ExpChart.ad_skew H.smooth,neg_add_eq_zero] at t
  exact t.symm

include h in
theorem raise_summand (z : d.column x 1 = 0) (b : OrthonormalBasis I ℝ U) (u v : U)
    (M : Model H W) :
    M.infinitesimal ((d.lower u)†)
      (e.ad (i (d.lower v x)) (i (d.lower v (d.shell b x)))) =
    (2 * (μ (coroot α) - 2 + Fintype.card I)) •
      e.ad (i (d.lower u x)) (i (d.lower v (d.lower v x))) -
      (4:ℝ) • e.ad (i (⟪u,v⟫ • d.lower v x)) (i (d.shell b x)) := by
  rw [M.bracket (d.upper u).1,M.first (d.upper u).1,d.first_raising h,d.descendant_raising h b,
    map_smul i,map_smul e.ad,smul_apply,d.trace_crossed z b,map_add i,map_add,
    map_smul i,map_smul i,map_smul,map_smul,d.diagonal_crossed z,
    map_smul i,map_smul e.ad,smul_apply]
  module

end Data

end QINilpotent.PaperII.RankOne
