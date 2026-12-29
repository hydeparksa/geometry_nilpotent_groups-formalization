module

public import QINilpotent.PaperII.SymbolTestElimination.Evaluate

/-! The twisted closure test on the ideal. On a cycle inside the ideal, the
insertion identity passes the same evaluation to a chain one degree higher.
The iteration must terminate by the Carnot degree bound. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : L →ₗ[ℝ] End ℂ M} {ξ : V →ₗ[ℝ] ℂ}
    {R : Type*} [AddCommMonoid R] [Module ℝ R] {U : R →ₗ[ℝ] M} {w : R →ₗ[ℝ] ℂ}
variable {f : Frame H Y μ} {P : Gauge H n} {Θ : Chain L (n+1) →ₗ[ℝ] M}
variable {F γ : Chain L (n+1) →ₗ[ℝ] M}
    {χ : Chain L (n+1) →ₗ[ℝ] ℂ}
    (b : Evaluation (X.comp i) F ξ χ) (h : Normal f X P q F γ)

include h b

theorem Normal.zero_on_kernel (g : Generated (fullGroup H.horizontal) Y μ)
    (hX : Brackets e X) (a : NoHigher H Y μ n q δ)
    (η : V →L[ℝ] ℝ) (t : ∀ v, ξ v = η v) (u : v ∈ hSpace T μ) (e₀ : η v = 1)
    (p : Pure H μ j δ B) (d : q ≤ j) (m : Cycle e B) (z : cap (axis H η) _ B = 0)
    (k : ℕ) (k₀ : (n+1)*(c+1) < j+k) : b.value (j-q) (γ B) = 0 := by
  induction k generalizing j B with
  | zero =>
    have w : B = 0 := by
      by_contra v
      have := degree_bound H p.1 v
      omega
    rw [w,map_zero,map_zero]
  | succ k ih =>
    have r := letter_of_weight g u
    rw [sub_self] at r
    have r' := p.insert r
    rw [zero_add (δ),zero_add (1:ℕ),Nat.add_comm 1 j] at r'
    have h₀ : δ-δ ∈ cone H Y := by rw [sub_self]; exact (cone H Y).zero_mem
    have y := Normal.twist b h hX η t r' (by
      intro k _ s _ _ l
      exact Normal.order b h g hX a l (lower_loss f k h₀))
    have ev : axis H η (i v) = 1 := by
      change η (H.first (i v)) = 1
      rwa [H.first_incl]
    rw [ih (r'.boundary g) (by omega) (boundary_cycle H _)
      (cycle_insert H η ev z m) (by omega),zero_add,cap_insert_id ev z,
      Nat.add_sub_cancel] at y
    exact y

theorem Normal.restriction (g : Generated (fullGroup H.horizontal) Y μ)
    (hX : Brackets e X) (a : NoHigher H Y μ n q δ)
    (η : V →L[ℝ] ℝ) (t : ∀ v, ξ v = η v) (u : v ∈ hSpace T μ) (e₀ : η v = 1)
    (p : Pure H μ q δ B) (m : Cycle e B) (z : cap (axis H η) _ B = 0) :
    χ B = 0 := by
  have y := Normal.zero_on_kernel b h g hX a η t u e₀ p le_rfl m z ((n+1)*(c+1)+1) (by omega)
  rw [h.base p.1,Nat.sub_self,(b.start _).2] at y
  exact y

end SymbolTest

end QINilpotent.PaperII
