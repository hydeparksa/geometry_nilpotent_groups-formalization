module

public import QINilpotent.PaperII.SymbolLossIdeal.Functional

/-! Lifting on the ideal. Above the current degree, the absence of the relevant homology class permits one further correction. Descending induction starts beyond the last stratum. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {P : Gauge H 1} {ℓ : Chain L 1 →ₗ[ℝ] ℂ}
  (g : Generated (fullGroup H.horizontal) Y μ)

include g

theorem lift_steps (d : Line Y μ) (t : NoHigher H Y μ 1 q δ)
    (a : δ-κ ∈ cone H Y) (p : Pure H μ j κ C₁)
    (z : cap (axis H d.α) 0 C₁ = 0) (h : q ≤ j+1) (m : ℕ) (u : c+1 < j+m) :
    ∃ B : Chain L 2, Pure H μ (j+1) κ B ∧ Cycle e B ∧ cap (axis H d.α) 1 B = C₁ := by
  induction m generalizing j C₁ with
  | zero =>
    have e : C₁ = 0 := by
      by_contra v
      have := degree_bound H p.1 v
      omega
    refine ⟨0,(chains H μ κ _ _).zero_mem,(cycle_iff H).mpr (map_zero _),?_⟩
    rw [e,map_zero]
  | succ m ih =>
    let C := insertAt 1 (i d.x) C₁
    have r := insert_degree g d p
    have l := cycle_insert H d.α (top_axis H d) z (point_cycle H C₁)
    obtain ⟨B,b,v,w⟩ := ih (r.boundary g) l (by omega) (by omega)
    obtain ⟨E,k,e⟩ := lift_boundary g b (t (by omega) a b v)
    refine ⟨C + cap (axis H d.α) 2 E,(chains H μ κ _ _).add_mem r (cap_degree g d k),?_,?_⟩
    · have eq := boundary_cap H d.α E
      rw [e,w,negative] at eq
      apply (cycle_iff H).mpr
      rw [map_add,show boundaryMap H 1 C = _ from eq,add_comm,cancellation]
    rw [map_add,cap_twice,add_zero,cap_insert_id (top_axis H d) z]

theorem lift_cycle (d : Line Y μ) (t : NoHigher H Y μ 1 q δ)
    (a : δ-κ ∈ cone H Y) (p : Pure H μ j κ C₁)
    (z : cap (axis H d.α) 0 C₁ = 0) (h : q ≤ j+1) :
    ∃ B : Chain L 2, Pure H μ (j+1) κ B ∧ Cycle e B ∧ cap (axis H d.α) 1 B = C₁ :=
  lift_steps g d t a p z h (c+2) (by omega)

theorem Divides.lower_weight (h : Divides R P d w ℓ) (k : R.Highest Y μ δ w)
    (t : NoHigher H Y μ 1 q δ) (a : δ-κ ∈ cone H Y)
    (p : Pure H μ j κ C₁) (z : cap (axis H d.α) 0 C₁ = 0) (r : q ≤ j+1)
    (m : X ∈ lowering (fullGroup H.horizontal) Y) :
    ℓ (pushChain (extend H (NormedSpace.exp X)) 1 C₁) = ℓ C₁ := by
  obtain ⟨B,_,u,e⟩ := lift_cycle g d t a p z r
  rw [← e]
  exact h.lower g k m u

end SymbolLoss

end QINilpotent.PaperII
