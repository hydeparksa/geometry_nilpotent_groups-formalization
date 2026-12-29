module

public import QINilpotent.PaperII.RankString.Column

/-! The first and all subsequent brackets of the string are killed by the raising operators. -/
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

include h in
theorem column_killed (M : Model H W) (u v : U) (n : ℕ) :
    M.infinitesimal ((d.lower u)†) (d.column x (n+1) v) = 0 := by
  induction n with
  | zero =>
    rw [d.column_step,d.column_zero,M.bracket (d.upper u).1,M.first (d.upper u).1,
      d.kills h,d.first_raising h,map_zero,map_zero,zero_apply,map_smul i,map_smul,
      ExpChart.ad_self H.smooth,smul_zero,zero_add]
  | succ n ih =>
    rw [d.column_step,M.bracket (d.upper u).1,d.kills h,ih]
    simp

theorem fixed_flow (M : Model H W) (a : X ∈ alg (fullGroup H.horizontal))
    (p : M.infinitesimal X u = 0) (s : ℝ) : extend H (flow X s) u = u := by
  have b : M.ρ.d X (M.map.symm u) = 0 := by
    apply M.map.injective
    rw [map_zero]
    exact p
  have f := M.intertwine ((closed_full H).line a s) (M.map.symm u)
  rwa [M.ρ.fixes (closed_full H) a b,M.map.apply_symm_apply] at f

include h in
theorem column_fixed (u v : U) (n : ℕ) (s : ℝ) :
    extend H (flow ((d.lower u)†) s) (d.column x (n+1) v) = d.column x (n+1) v := by
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  exact fixed_flow M (d.upper u).1 (d.column_killed h M u v n) s

include h in
theorem summit_fixed (u : U) (s : ℝ) :
    extend H (flow ((d.lower u)†) s) (i x) = i x := by
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  exact fixed_flow M (d.upper u).1 (by rw [M.first (d.upper u).1,d.kills h,map_zero]) s

end Data

end QINilpotent.PaperII.RankOne
