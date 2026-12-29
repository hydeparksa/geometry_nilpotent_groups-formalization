module

public import QINilpotent.PaperII.Pfaffian.Form

/-! The ten bracket terms with the signs of the invariant differential used in Paper II. -/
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
    (Q : LinearMap.BilinForm ℝ E) (sym : ∀ a b, Q a b = Q b a)
omit [FiniteDimensional ℝ V]

theorem expansion (v : Fin 5 → L) :
    ce e (R.square Q sym) v =
      -R.pf Q (e.ad (v 0) (v 1)) (v 2) (v 3) (v 4)
      + R.pf Q (e.ad (v 0) (v 2)) (v 1) (v 3) (v 4)
      - R.pf Q (e.ad (v 0) (v 3)) (v 1) (v 2) (v 4)
      + R.pf Q (e.ad (v 0) (v 4)) (v 1) (v 2) (v 3)
      - R.pf Q (e.ad (v 1) (v 2)) (v 0) (v 3) (v 4)
      + R.pf Q (e.ad (v 1) (v 3)) (v 0) (v 2) (v 4)
      - R.pf Q (e.ad (v 1) (v 4)) (v 0) (v 2) (v 3)
      - R.pf Q (e.ad (v 2) (v 3)) (v 0) (v 1) (v 4)
      + R.pf Q (e.ad (v 2) (v 4)) (v 0) (v 1) (v 3)
      - R.pf Q (e.ad (v 3) (v 4)) (v 0) (v 1) (v 2) := by
  rw [ce_apply H,terms,Fin.sum_univ_four,
    show Finset.Ici (0 : Fin 4) = {0,1,2,3} by decide,
    show Finset.Ici (1 : Fin 4) = {1,2,3} by decide,
    show Finset.Ici (2 : Fin 4) = {2,3} by decide,
    show Finset.Ici (3 : Fin 4) = {3} by decide]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1,2,3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton]
  change -(((-1:ℤ)^0 • R.pf Q (e.ad (v 0) (v 1)) (v 2) (v 3) (v 4) +
       ((-1:ℤ)^1 • R.pf Q (e.ad (v 0) (v 2)) (v 1) (v 3) (v 4) +
       ((-1:ℤ)^2 • R.pf Q (e.ad (v 0) (v 3)) (v 1) (v 2) (v 4) +
       (-1:ℤ)^3 • R.pf Q (e.ad (v 0) (v 4)) (v 1) (v 2) (v 3)))) +
     ((-1:ℤ)^2 • R.pf Q (e.ad (v 1) (v 2)) (v 0) (v 3) (v 4) +
       ((-1:ℤ)^3 • R.pf Q (e.ad (v 1) (v 3)) (v 0) (v 2) (v 4) +
       (-1:ℤ)^4 • R.pf Q (e.ad (v 1) (v 4)) (v 0) (v 2) (v 3))) +
     ((-1:ℤ)^4 • R.pf Q (e.ad (v 2) (v 3)) (v 0) (v 1) (v 4) +
       (-1:ℤ)^5 • R.pf Q (e.ad (v 2) (v 4)) (v 0) (v 1) (v 3)) +
     ((-1:ℤ)^6 • R.pf Q (e.ad (v 3) (v 4)) (v 0) (v 1) (v 2))) = _
  norm_num
  ring

end Tower

end QINilpotent.PaperII.RankOne
