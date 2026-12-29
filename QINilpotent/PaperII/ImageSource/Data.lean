module

public import QINilpotent.PaperII.ImageGeneration.Last

/-! The highest line, with chosen generators of all the simple lowering spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {ι : Type*} {R : Rules ι}

structure Source (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (x : V) {ι : Type*} (R : Rules ι) extends Summit M Y μ x where
  F : ι → V →L[ℝ] V
  simple : ∀ j, ∃ α ∈ nodes M Y, F j ∈ rootSpace M T (-α)
  cover : ∀ α ∈ nodes M Y, rootSpace M T (-α) ≤ Submodule.span ℝ (Set.range F)
  weight : ∀ i j, br ((F i)†) (F j) x = R.mark i j • x
  relation : ∀ i j k, br (br ((F i)†) (F j)) (F k) = R.scale i j k • F (R.index i j k)

namespace Source
variable (s : Source M Y μ x R)

theorem kills (j : ι) : ((s.F j)†) x = 0 := by
  obtain ⟨α,a,l⟩ := s.simple j
  have b := s.torus.adj_root s.closed s.polar l
  rw [neg_neg] at b
  exact s.highest.kills (mem_raising a.1.1 b) s.top

noncomputable def peak : Peak R V where
  top := x
  F i := (s.F i).toLinearMap
  E i := ((s.F i)†).toLinearMap
  killed := s.kills
  marked := s.weight
  move i j k v := apply_br (s.relation i j k) v

theorem peak_highest : s.peak.Highest (innerₗ V x) := by
  constructor
  · change ⟪x,x⟫ = 1
    rw [real_inner_self_eq_norm_sq,s.unit,one_pow]
  intro j v
  change ⟪x,s.F j v⟫ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left,s.kills,inner_zero_left]

end Source

end QINilpotent.PaperII.Images
