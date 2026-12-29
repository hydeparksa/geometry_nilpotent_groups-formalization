module

public import QINilpotent.PaperII.SecondLevel.Rotation

/-! A degree-two test for commutation with the trace. -/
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

noncomputable def doubleTrace (b : OrthonormalBasis I ℝ U) (x : V) :=
  ∑ j, e.ad (i (d.lower (b j) x)) (i (d.lower (b j) (d.shell b x)))

include h

theorem doubleTrace_based (a : Based (fullGroup H.horizontal) Y μ α X)
    (b : OrthonormalBasis I ℝ U) : extend H X (d.doubleTrace b x) = d.doubleTrace b x := by
  have t : ∀ u v, extend H X (e.ad u v) = e.ad (extend H X u) (extend H X v) := by
    obtain ⟨a,m,rfl⟩ := a.full
    exact Homology.bracket (extend_realises H m)
  have f : ∀ y, extend H X (i y) = i (X y) := (extend_lift H (subset_closure a.full)).first
  simp only [doubleTrace,map_sum,t,f,d.cross a.chamber,d.shell_change b a.chamber,a.top _ h.top]
  let a' := ((ContinuousLinearMap.coeLM ℝ).comp e.ad.toLinearMap).comp (d.column x 0)
  exact d.trace a.chamber b a' (d.column (d.shell b x) 0)

theorem doubleTrace_axis (b : OrthonormalBasis I ℝ U) :
    d.doubleTrace b x ∈ eig (axis H α) (2 * μ (coroot α) - 8) := by
  obtain ⟨_,r⟩ := d.axis_realised
  rw [show 2 * μ (coroot α) - 8 = μ (coroot α) - 2 + (μ (coroot α) - 6) by ring]
  exact Submodule.sum_mem _ fun j _ =>
    ad_eig r (d.axis_first (d.first_weight h (b j))) (d.axis_first (d.descendant_weight h b (b j)))

theorem doubleTrace_zero [FiniteDimensional ℝ U] (b : OrthonormalBasis I ℝ U)
    (p : 4 < μ (coroot α)) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    d.doubleTrace b x = 0 := by
  by_contra n
  apply bad
  refine d.fixed_test h (j := 1) (by decide) ?_ n (mem_eig.mp (d.doubleTrace_axis h b))
    (by linarith) fun _ a => d.doubleTrace_based h a b
  exact Submodule.sum_mem _ fun _ _ => mem_next_stratum _ (mem_first_stratum _ _ _)

end Data

end QINilpotent.PaperII.RankOne
