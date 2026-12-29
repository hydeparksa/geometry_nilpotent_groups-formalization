module

public import QINilpotent.PaperII.SecondLevel.Column

/-! The symmetric and alternating parts of the differentiated first relation. -/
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

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    
include d

theorem differentiate (a : X ∈ alg (fullGroup H.horizontal))
    (p : e.ad (i x) (i y) = 0) : e.ad (i (X x)) (i y) + e.ad (i x) (i (X y)) = 0 := by
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  rw [← M.first a y,← M.bracket a,p,map_zero]

theorem crossed (z : d.column x 1 = 0) (u v : U) :
    e.ad (i (d.lower u x)) (i (d.lower v x)) + e.ad (i x) (i (d.lower u (d.lower v x))) = 0 :=
  d.differentiate (d.member u).1 (congrArg (fun f : U →ₗ[ℝ] L => f v) z)

theorem first_commute (z : d.column x 1 = 0) (u v : U) :
    e.ad (i (d.lower u x)) (i (d.lower v x)) = 0 := by
  have t := d.crossed z v u
  rw [ExpChart.ad_skew H.smooth,d.commute_lower v u] at t
  apply (smul_eq_zero.mp (show (2:ℝ) • e.ad (i (d.lower u x)) (i (d.lower v x)) = 0 by
    rw [two_smul]
    linear_combination (norm := abel) d.crossed z u v - t)).resolve_left
  norm_num

theorem second_commute (z : d.column x 1 = 0) (u v : U) :
    e.ad (i x) (i (d.lower u (d.lower v x))) = 0 := by
  simpa only [d.first_commute z,zero_add] using d.crossed z u v

theorem trace_commute (z : d.column x 1 = 0) (b : OrthonormalBasis I ℝ U) :
    e.ad (i x) (i (d.shell b x)) = 0 := by
  simp only [shell,map_sum,d.second_commute z,Finset.sum_const_zero]

end Data

end QINilpotent.PaperII.RankOne
