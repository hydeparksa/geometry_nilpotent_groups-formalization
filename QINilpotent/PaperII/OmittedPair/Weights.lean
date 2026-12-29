module

public import QINilpotent.PaperII.OmittedPair.Compact

/-! The bottom line and the lowering space supply the two pairings. Their weights are respectively the original highest weight and two. -/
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
    {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {F : E →ₗ⁅ℝ⁆ E} {ξ : I → E}
namespace Tower
variable {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}

structure Opposite (f : Frame P U r) (b : E) : Prop where
  positive : 0 < r
  live : P.T b f.p ≠ 0
  lowest : ∀ u, ⁅f.F u,b⁆ = 0
  value : ∀ u, ‖u‖ = 1 → ⁅⁅f.R u,f.F u⁆,b⁆ = (-r) • b
  commute : ∀ u v, ⁅f.F u,f.F v⁆ = 0
  paired : ∀ u, ‖u‖ = 1 → P.T (f.F u) (f.R u) ≠ 0

namespace Opposite
variable (p : Opposite f b)
include p

theorem scalar (m : ℕ) : Highest f m (opposite P b) r :=
  trace_highest P f m p.positive (fun u _ => p.lowest u) (fun u e _ => p.value u e)

theorem scalar_live : opposite P b f.p f.p ≠ 0 :=
  trace_live P (ξ := fun _ : Unit => b) (i := ()) p.live

theorem transverse (w : OrthonormalBasis I ℝ U) (m : ℕ) : Highest f m (lowers f w) 2 :=
  trace_highest P f m (by norm_num) (fun u i => p.commute u (w i)) (by
    intro u e i
    rw [f.mixed,mixedParameter_same u e,map_smul])

theorem transverse_live (w : OrthonormalBasis I ℝ U) (e : ‖a₁‖ = 1) :
    lowers f w (f.R a₁) (f.R a₁) ≠ 0 := by
  have t : ∃ i, P.T (f.F (w i)) (f.R a₁) ≠ 0 := by
    by_contra! h
    apply p.paired a₁ e
    have q := congrArg (fun u => P.T (f.F u) (f.R a₁)) (w.sum_repr' a₁)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,smul_zero,
      Finset.sum_const_zero] using q.symm
  obtain ⟨i,r⟩ := t
  exact trace_live P (ξ := fun i => f.F (w i)) (i := i) r

end Opposite
end Tower

end QINilpotent.PaperII.RankOne
