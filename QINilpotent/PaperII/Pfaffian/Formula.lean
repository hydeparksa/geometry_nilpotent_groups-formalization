module

public import QINilpotent.PaperII.OmittedLayer.Action

/-! The three pairings of four arguments. This is half the contracted exterior square of the omitted bracket. -/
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
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
namespace Tower
variable (R : Tower H P m)
    (Q : LinearMap.BilinForm ℝ E)
    (sym : ∀ a b, Q a b = Q b a)
omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L]
noncomputable def pf (x y z w : L) :=
  Q (R.omitted x y) (R.omitted z w) - Q (R.omitted x z) (R.omitted y w) +
    Q (R.omitted x w) (R.omitted y z)

include sym in
theorem swap₁ (x y z w : L) : R.pf Q y x z w = -R.pf Q x y z w := by
  rw [pf,pf,R.skew y x,map_neg,LinearMap.neg_apply,sym (R.omitted y z),sym (R.omitted y w)]
  ring

theorem swap₂ (x y z w : L) : R.pf Q x z y w = -R.pf Q x y z w := by
  rw [pf,pf,R.skew z y,map_neg]
  ring

theorem swap₃ (x y z w : L) : R.pf Q x y w z = -R.pf Q x y z w := by
  rw [pf,pf,R.skew w z,map_neg]
  ring

include sym in
theorem zero₁ (x y z : L) : R.pf Q x x y z = 0 :=
  self_eq_neg.mp (R.swap₁ Q sym x x y z)

theorem zero₂ (x y z : L) : R.pf Q x y y z = 0 :=
  self_eq_neg.mp (R.swap₂ Q x y y z)

theorem zero₃ (x y z : L) : R.pf Q x y z z = 0 :=
  self_eq_neg.mp (R.swap₃ Q x y z z)

end Tower

end QINilpotent.PaperII.RankOne
