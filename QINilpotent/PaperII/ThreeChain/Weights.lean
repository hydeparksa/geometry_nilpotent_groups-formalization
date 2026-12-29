module

public import QINilpotent.PaperII.ThreeChain.Definition

/-! The three-chain has even ordinary degree and loss two. -/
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

theorem three_weight {s : ℝ} (p : z₁ ∈ eig A r)
    (q : ∀ u, F₁ u ∈ eig A s) (a : ∀ u, F₂ u ∈ eig A t) :
    three b z₁ F₁ F₂ ∈ level A 3 (r+s+t) := by
  rw [eigen,three,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [triple_push,mem_eig.mp p,mem_eig.mp (q _),mem_eig.mp (a _),triple_scale,
    Real.exp_add,Real.exp_add]

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U) (h : Summit (fullGroup H.horizontal) Y μ x)

noncomputable def chain (x : V) (b : OrthonormalBasis I ℝ U) (n : ℕ) :=
  three b (i x) (d.column x (n+1)) (d.column x (n+2))

theorem chain_degree (b : OrthonormalBasis I ℝ U) (n : ℕ) :
    d.chain x b n ∈ grade e D (2*n+6) 3 := by
  intro r p
  rw [chain,three,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [triple_push,H.linear_first p,H.weight (d.column_degree _ _) p,
    H.weight (d.column_degree _ _) p,triple_scale,
    show 2*n+6 = 1 + (n+1+1) + (n+2+1) by omega,
    pow_add r (1 + (n+1+1)),pow_add r 1,pow_one]

include h in
theorem chain_axis (b : OrthonormalBasis I ℝ U) (n : ℕ) :
    d.chain x b n ∈ level (axis H α) 3 ((2*n+6:ℝ) * μ (coroot α) - 4) := by
  have t := three_weight (b := b) (d.summit_axis h) (fun u => d.column_axis h u (n+1))
    (fun u => d.column_axis h u (n+2))
  unfold chain
  convert t using 2
  push_cast
  ring

include h in
theorem chain_loss (b : OrthonormalBasis I ℝ U) (n : ℕ) :
    d.chain x b n ∈ level (lossMap H μ α) 3 (-4) := by
  have t := three_weight (b := b) (d.no_loss h) (fun u => d.unit_loss h u (n+1))
    (fun u => d.unit_loss h u (n+2))
  norm_num at t
  exact t

end Data

end QINilpotent.PaperII.RankOne
