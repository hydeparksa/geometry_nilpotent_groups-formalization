module

public import QINilpotent.PaperII.SecondLevel.Summand

/-! The last commutation needed for the enlarged plane. -/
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
    (h : Summit (fullGroup H.horizontal) Y μ x)

include h

theorem raise_doubleTrace (z : d.column x 1 = 0) (b : OrthonormalBasis I ℝ U) (u : U)
    (M : Model H W) :
    M.infinitesimal ((d.lower u)†) (d.doubleTrace b x) =
    (2 * (μ (coroot α) - 4 + Fintype.card I)) • e.ad (i (d.lower u x)) (i (d.shell b x)) := by
  have t : ∑ j, ⟪u,b j⟫ • d.lower (b j) x = d.lower u x := by
    change ∑ j, ⟪u,b j⟫ • d.lowerOne x (b j) = d.lowerOne x u
    simp_rw [real_inner_comm _ u,← map_smul]
    rw [← map_sum,b.sum_repr']
  unfold doubleTrace
  rw [map_sum]
  simp only [d.raise_summand h z b u _ M,Finset.sum_sub_distrib,← Finset.smul_sum]
  simp_rw [ExpChart.ad_skew H.smooth _ (i (d.shell b x))]
  rw [Finset.sum_neg_distrib,← map_sum,← map_sum,← map_sum,← map_sum,t]
  change _ • e.ad (i (d.lower u x)) (i (d.shell b x)) - _ = _
  rw [ExpChart.ad_skew H.smooth (i (d.shell b x))]
  module

theorem shell_first [FiniteDimensional ℝ U] (b : OrthonormalBasis I ℝ U) (u : U)
    (p : 4 < μ (coroot α)) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    e.ad (i (d.lower u x)) (i (d.shell b x)) = 0 := by
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  have t := d.raise_doubleTrace h (d.column_one_zero h (by linarith) bad) b u M
  rw [d.doubleTrace_zero h b p bad,map_zero] at t
  exact (smul_eq_zero.mp t.symm).resolve_left (by
    have := sub_pos.mpr p
    have : 0 < μ (coroot α) - 4 + Fintype.card I := by positivity
    positivity)

end Data

end QINilpotent.PaperII.RankOne
