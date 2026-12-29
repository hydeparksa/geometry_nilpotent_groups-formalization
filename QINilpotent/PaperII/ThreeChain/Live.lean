module

public import QINilpotent.PaperII.ThreeChain.Detection

/-! Consecutive final columns give a non-zero three-chain without a separate irreducibility argument. -/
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
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

theorem three_live (b : OrthonormalBasis I ℝ U) (x₀ : x ≠ 0) (m : d.column x (n+2) ≠ 0) :
    three b (i x) (d.column x (n+1)) (d.column x (n+2)) ≠ 0 := by
  obtain ⟨p,hp⟩ : ∃ p : L →L[ℝ] ℝ, p (i x) ≠ 0 := by
    by_contra! h
    exact x₀ (H.injective (by rw [map_zero]; exact form_sep (fun p => by rw [h,map_zero])))
  let ξ := p.comp (H.layer 0).toContinuousLinearMap
  have a : ξ (i x) ≠ 0 := by
    change p (H.layer 0 (i x)) ≠ 0
    rwa [H.layer_eq (mem_first_stratum _ _ _)]
  refine detect b _ ξ a ?_ ?_ ?_ m
  · intro u
    change p (H.layer 0 _) = 0
    rw [H.layer_zero (by omega) (d.column_degree u (n+1)),map_zero]
  · intro u
    change p (H.layer 0 _) = 0
    rw [H.layer_zero (by omega) (d.column_degree u (n+2)),map_zero]
  intro ζ
  let δ := ζ.comp (H.layer (n+2)).toContinuousLinearMap
  refine ⟨δ.comp (e.ad (i x)),δ,fun u => ⟨?_,rfl,?_⟩⟩
  · change ζ (H.layer (n+2) _) = 0
    rw [H.layer_zero (by omega) (d.column_degree u (n+1)),map_zero]
  change ζ (H.layer (n+2) _) = _
  rw [H.layer_eq (d.column_degree u (n+2))]

end Data

end QINilpotent.PaperII.RankOne
