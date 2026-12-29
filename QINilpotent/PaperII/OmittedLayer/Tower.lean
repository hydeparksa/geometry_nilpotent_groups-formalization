module

public import QINilpotent.PaperII.OmittedLayer.Last

/-! A generating map and its comparison with all surviving layers. A related pair is a simultaneous evaluation in the matrix and Carnot algebras. -/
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
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}

structure Tower (H : Stratified e D i c) (P : PeriodicModel.Pair ℝ E) (m : ℕ) where
  last : Last H m
  input : P.P →ₗ[ℝ] L
  image : input.range = i.range
  compare :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Comparison input

namespace Tower
variable (R : Tower H P m)
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]
-- All degree indices here and below start at zero.

noncomputable def joint (j : ℕ) : Submodule ℝ (E × L) :=
  let _ := ExpChart.lieRing H.smooth
  let _ := ExpChart.lieAlgebra H.smooth
  RealLayers.joint R.input j

theorem strata (j : ℕ) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.words R.input.range j = stratum e i j := by
  intro chart algebra
  rw [R.image]
  exact words_stratum H j

theorem alive (p : j ≤ m) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.words R.input.range j ≠ ⊥ := by
  intro chart algebra
  rw [R.strata]
  exact R.last.live p

theorem first (g : (a,u) ∈ R.joint j) : a ∈ P.part ((j:ℤ)+1) := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    exact RealLayers.first (θ := R.input) g

theorem second (g : (a,u) ∈ R.joint j) : u ∈ stratum e i j := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    rw [← R.strata]
    exact RealLayers.second (θ := R.input) g

theorem lift (p : j ≤ m) (h : a ∈ P.part ((j:ℤ)+1)) : ∃ v, (a,v) ∈ R.joint j := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    exact R.compare.exists_image (R.alive p) h

theorem source (h : u ∈ stratum e i j) : ∃ a, (a,u) ∈ R.joint j := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    rw [← R.strata] at h
    exact RealLayers.second_lift h

theorem unique (g : (a,u) ∈ R.joint j) (h : (a,v) ∈ R.joint j) : u = v := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    exact R.compare.respects.unique g h

theorem injective (p : j ≤ m) (g : (a,u) ∈ R.joint j) (h : (b,u) ∈ R.joint j) : a = b := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    have q : (a-b,u-u) ∈ R.joint j := (R.joint j).sub_mem g h
    rw [sub_self] at q
    exact sub_eq_zero.mp (R.compare.kernel (R.alive p) q)

theorem bracket (g : (a,u) ∈ R.joint j) (h : (b,v) ∈ R.joint k) :
    (⁅a,b⁆,e.ad u v) ∈ R.joint (j+k+1) := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    exact RealLayers.joint_bracket (θ := R.input) g h

end Tower

end QINilpotent.PaperII.RankOne
