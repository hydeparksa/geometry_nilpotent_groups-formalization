module

public import QINilpotent.PaperII.SecondLevel.Second

/-! The obstruction in degree two obtained from the trace of the second lowering. -/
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

include d h

theorem shell_commutes [FiniteDimensional ℝ U] (b : OrthonormalBasis I ℝ U)
    (p : 2 < μ (coroot α)) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    e.ad (i x) (i (d.shell b x)) = 0 := by
  by_contra n
  obtain ⟨_,r⟩ := d.axis_realised
  have a := ad_eig r (d.summit_axis h) (d.axis_first (d.shell_weight h b))
  apply bad
  refine d.fixed_test h (j := 1) (by decide)
    (mem_next_stratum x (mem_first_stratum _ _ _)) n (mem_eig.mp a) (by linarith) ?_
  intro X m
  have l := extend_lift H (subset_closure m.full)
  change (extend H X).toLinearMap _ = _
  rw [l.generator,l.first,d.shell_change b m.chamber,m.top _ h.top]

theorem column_one_zero [FiniteDimensional ℝ U]
    (p : 2 < μ (coroot α)) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    d.column x 1 = 0 := by
  let b := stdOrthonormalBasis ℝ U
  have z := d.shell_commutes h b p bad
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  apply LinearMap.ext
  intro u
  have t := congrArg (M.infinitesimal ((d.lower u)†)) z
  rw [M.bracket (d.upper u).1,M.first (d.upper u).1,d.kills h,d.shell_raising h b,
    map_zero,map_zero,zero_apply,zero_add,map_smul i,map_smul,map_zero] at t
  exact (smul_eq_zero.mp t).resolve_left (by
    have := sub_pos.mpr p
    have : 0 < μ (coroot α) - 2 + Fintype.card (Fin (finrank ℝ U)) := by positivity
    positivity)

end Data

end QINilpotent.PaperII.RankOne
