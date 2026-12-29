module

public import QINilpotent.PaperII.OmittedLayer.Equivariance

/-! The omitted bracket transforms in the same way as the corresponding matrix model. We only need the lowerings, the coroot and the compact group. -/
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
namespace Tower
variable {R : Tower H P m}
    {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}
namespace On
variable (l : R.On f d h g)
include l

theorem low (M : Model H W) (w : U) (u v : L) :
    R.omitted (M.infinitesimal (d.lower w) u) v + R.omitted u (M.infinitesimal (d.lower w) v)
      = ⁅f.F w,R.omitted u v⁆ :=
  R.derive (l.infinitesimal M (d.member w).1 (f.low w) (f.lower d h g w))
    (leibniz_lie (f.F w)) u v

theorem height (M : Model H W) (p : ‖a₁‖ = 1) (u v : L) :
    R.omitted (M.infinitesimal (coroot α).val u) v +
      R.omitted u (M.infinitesimal (coroot α).val v) = ⁅⁅f.R a₁,f.F a₁⁆,R.omitted u v⁆ :=
  R.derive (l.infinitesimal M (d.torus.le (coroot α).property) (P.kk (f.high a₁) (f.low a₁))
    (f.height d h g p)) (leibniz_lie _) u v

theorem compact (p : Based (fullGroup H.horizontal) Y μ α X) (F : E →ₗ⁅ℝ⁆ E)
    (a : F f.p = f.p) (b : ∀ u, F (f.F u) = f.F (d.change X u)) (u v : L) :
    R.omitted (extend H X u) (extend H X v) = F (R.omitted u v) :=
  R.natural (l.symmetry p F a b) (F.map_lie) u v

end On
end Tower

end QINilpotent.PaperII.RankOne
