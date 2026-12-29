module

public import QINilpotent.PaperII.ThreeChain.Definition

/-! Separate the highest slot and test the remaining pair with a covector and its pullback by the bracket. -/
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

theorem evaluate_three (a : ξ z₂ = 0) (b : ξ z₃ = 0) (c : ζ z₂ = 0)
    (e : η z₂ = ζ z₃) :
    triple z₁ z₂ z₃ (wedge ξ (Relation.area η ζ)) = ξ z₁ * (ζ z₃)^2 := by
  rw [triple_apply,Forms.wedge_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (-1:ℤ)^0 • (ξ z₁ * Relation.area η ζ ![z₂,z₃]) +
    ((-1:ℤ)^1 • (ξ z₂ * _) + (-1:ℤ)^2 • (ξ z₃ * _)) = _
  rw [Relation.area_apply]
  simp [a,b,c,e,pow_two]

theorem detect (b : OrthonormalBasis I ℝ U) (x : L) (ξ : L →L[ℝ] ℝ)
    (nz : ξ x ≠ 0) (a : ∀ u, ξ (F₁ u) = 0) (c : ∀ u, ξ (F₂ u) = 0)
    (p : ∀ ζ : L →L[ℝ] ℝ, ∃ η δ : L →L[ℝ] ℝ,
      ∀ u, δ (F₁ u) = 0 ∧ η (F₁ u) = δ (F₂ u) ∧ δ (F₂ u) = ζ (F₂ u))
    (live : F₂ ≠ 0) : three b x F₁ F₂ ≠ 0 := by
  intro z
  apply live
  apply LinearMap.ext
  intro u
  change F₂ u = 0
  apply form_sep
  intro ζ
  obtain ⟨η,δ,q⟩ := p ζ
  have t := DFunLike.congr_fun z (wedge ξ (Relation.area η δ))
  change three b x F₁ F₂ _ = 0 at t
  simp only [three,sum_apply,evaluate_three (a _) (c _) (q _).1 (q _).2.1,(q _).2.2,
    ← Finset.mul_sum] at t
  have r := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (ζ (F₂ (b i)))).mp
    ((mul_eq_zero.mp t).resolve_left nz)
  rw [← b.sum_repr' u,map_sum,map_sum,map_zero]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul,map_smul,sq_eq_zero_iff.mp (r i hi),smul_zero]

end QINilpotent.PaperII.RankOne
