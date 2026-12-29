module

public import QINilpotent.PaperII.Binary.Detection

/-! At mark one the fourth bracket controls closure of the three-chain. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : ℕ} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)


include d h

theorem binary_third (p : finrank ℝ U = 1) (w : μ (coroot α) = 1)
    (f : H.tensor.first = ⊥) : d.column x 2 ≠ 0 := by
  intro z
  obtain ⟨u,a⟩ := d.parameter
  apply d.entry_detect h p a (q := 1) (by simpa) f
  intro j hj k hk
  have t : e.ad (i x) (d.entry x u 0 1) = 0 := by
    rw [entry,rung_zero,rung_succ,rung_zero]
    exact LinearMap.congr_fun z u
  interval_cases j <;> interval_cases k
  · rw [entry,ExpChart.ad_self H.smooth,map_zero]
  · exact t
  · rw [entry_skew,map_neg,t,neg_zero]
  rw [entry,ExpChart.ad_self H.smooth,map_zero]

theorem binary_closed (w : μ (coroot α) = 1) (a : ‖a₁‖ = 1)
    (z : d.column x 3 = 0) : e.ad (d.column x 1 a₁) (d.column x 2 a₁) = 0 := by
  let y := d.lower a₁ x
  let b := e.ad (i x) (i y)
  let c := e.ad (i x) b
  have g : e.ad (i x) c = 0 := LinearMap.congr_fun z a₁
  have r : d.lower a₁ y = 0 := by
    have r := (d.rung_end h (q := 1) (by simpa) a).2
    rw [rung_succ,rung_succ,rung_zero] at r
    exact r
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  have l := (d.member a₁).1
  have f : M.infinitesimal (d.lower a₁) b = 0 := by
    unfold b
    rw [M.bracket l,M.first l,r,map_zero,map_zero,add_zero]
    exact ExpChart.ad_self H.smooth _
  have s : M.infinitesimal (d.lower a₁) c = e.ad (i y) b := by
    unfold c
    rw [M.bracket l,f,map_zero,add_zero]
  have t := congrArg (M.infinitesimal (d.lower a₁)) g
  rw [M.bracket l,s,ExpChart.ad_leibniz H.smooth (i x) (i y) b,map_zero,
    show e.ad (i x) (i y) = b from rfl,ExpChart.ad_self H.smooth,zero_add] at t
  have u : e.ad (i y) c = 0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • e.ad (i y) c = 0 by rw [two_smul]; exact t)).resolve_left
    norm_num
  have v := ExpChart.ad_leibniz H.smooth (i x) (i y) c
  rw [g,u,map_zero,map_zero,add_zero] at v
  exact v.symm

end Data

end QINilpotent.PaperII.RankOne
