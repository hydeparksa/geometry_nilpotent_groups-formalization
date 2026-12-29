module

public import QINilpotent.PaperII.Enlarged.Proper

/-! In the absence of a positive test the enlargement is an abelian horizontal subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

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
    (h : Summit (fullGroup H.horizontal) Y μ x)

include h

theorem enlarged_flat [FiniteDimensional ℝ U] (b : OrthonormalBasis I ℝ U)
    (p : 4 < μ (coroot α)) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    Graph.Flat e i (d.enlarged b x).subtypeL := by
  have z := d.column_one_zero h (by linarith) bad
  have f (u : U) : e.ad (i x) (i (d.lower u x)) = 0 :=
    congrArg (fun F : U →ₗ[ℝ] L => F u) z
  have g (y : V) (m : y ∈ d.enlarged b x) (u : V) (a : e.ad (i x) (i u) = 0)
      (c : ∀ v, e.ad (i (d.lower v x)) (i u) = 0)
      (t : e.ad (i (d.shell b x)) (i u) = 0) : e.ad (i y) (i u) = 0 := by
    obtain ⟨y,k,r,rfl⟩ := (d.mem_enlarged b).mp m
    obtain ⟨s,w,rfl⟩ := d.mem_tangentPlane.mp k
    simp only [map_add,map_smul,add_apply,smul_apply,a,c,t,smul_zero,zero_add]
  intro y u
  change e.ad (i y.val) (i u.val) = 0
  rw [ExpChart.ad_skew H.smooth]
  suffices a : e.ad (i u.val) (i y.val) = 0 by rw [a,neg_zero]
  have r (y u : V) (a : e.ad (i y) (i u) = 0) : e.ad (i u) (i y) = 0 := by
    rw [ExpChart.ad_skew H.smooth,a,neg_zero]
  have t := d.trace_commute z b
  have w := fun u => d.shell_first h b u p bad
  exact g u.val u.property y.val
    (r _ _ (g _ y.property _ (ExpChart.ad_self H.smooth _) (fun v => r _ _ (f v)) (r _ _ t)))
    (fun v => r _ _ (g _ y.property _ (f v) (fun u => d.first_commute z u v) (r _ _ (w v))))
    (r _ _ (g _ y.property _ t w (ExpChart.ad_self H.smooth _)))

end Data

end QINilpotent.PaperII.RankOne
