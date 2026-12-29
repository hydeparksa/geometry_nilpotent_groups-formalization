module

public import QINilpotent.PaperII.Binary.Band

/-! Move the bracket towards the interior along an antidiagonal. -/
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


theorem entry_derivative (M : Model H W) (j k : ℕ) :
    M.infinitesimal (d.lower a₁) (d.entry x a₁ j k) =
      d.entry x a₁ (j+1) k + d.entry x a₁ j (k+1) := by
  unfold entry
  rw [M.bracket (d.member a₁).1,M.first (d.member a₁).1,rung_succ,rung_succ]

theorem entry_twice (z : d.entry x a₁ j k = 0) :
    (d.entry x a₁ (j+2) k + d.entry x a₁ (j+1) (k+1)) +
    (d.entry x a₁ (j+1) (k+1) + d.entry x a₁ j (k+2)) = 0 := by
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  have t := congrArg (M.infinitesimal (d.lower a₁)) (d.entry_lower z)
  rwa [map_add,d.entry_derivative,d.entry_derivative,map_zero] at t

include h in
theorem entry_retract (a : ‖a₁‖ = 1) (r : (j:ℝ) < μ (coroot α))
    (z : d.entry x a₁ (j+1) (k+1) = 0)
    (b : e.ad (i x) (d.entry x a₁ (j+1) k) = 0) :
    e.ad (i x) (d.entry x a₁ j (k+1)) = 0 := by
  have t := congrArg (e.ad (i x)) (d.entry_raise h a z)
  rw [map_add,map_smul,map_smul,b,smul_zero,add_zero,map_zero] at t
  exact (smul_eq_zero.mp t).resolve_left (by have := sub_pos.mpr r; positivity)

theorem entry_shift (z : d.entry x a₁ j k = 0)
    (b : e.ad (i x) (d.entry x a₁ (j+1) (k+1)) = 0)
    (c : e.ad (i x) (d.entry x a₁ (j+2) k) = 0) :
    e.ad (i x) (d.entry x a₁ j (k+2)) = 0 := by
  have t := congrArg (e.ad (i x)) (d.entry_twice z)
  rwa [map_add,map_add,map_add,c,b,zero_add,zero_add,zero_add,map_zero] at t

theorem entry_jacobi (b : d.entry x a₁ 0 j = 0) (c : d.entry x a₁ 0 k = 0) :
    e.ad (i x) (d.entry x a₁ j k) = 0 := by
  unfold entry at *
  rw [rung_zero] at b c
  rw [ExpChart.ad_leibniz H.smooth,b,c,map_zero,zero_apply,map_zero,zero_add]

end Data

end QINilpotent.PaperII.RankOne
