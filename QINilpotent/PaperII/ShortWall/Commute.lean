module

public import QINilpotent.PaperII.ShortWall.Kernel
public import QINilpotent.PaperII.ShortWall.Projection

/-! The noncommuting face would violate the second test. Pairing with a functional after transposition forces the projected square of the root vector into the horizontal centre. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}
    {b : R} {A : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ}

theorem Leader.commutes_face (f : Leader e i d Y b γ A) (p : 0 < d.height b)
    (s : InternalSimple d) (m : x ∈ d.row 0) (n : x ≠ 0) (k : A x = 0) :
    Path.Commutes e i (d.row 0) := by
  by_contra q
  obtain ⟨B,h,r⟩ := f.projection p
  apply f.acts
  intro u a
  let R := d.row 0
  have t : R.starProjection ((A†) (A u)) = 0 := by
    refine centre_zero s q (Submodule.starProjection_apply_mem _ _) (fun v j₀ => ?_)
    rw [ExpChart.ad_skew H.smooth,neg_eq_zero]
    by_contra w
    obtain ⟨ℓ,c,_⟩ := Submodule.exists_le_ker_of_notMem (mt (Submodule.mem_bot ℝ).mp w)
    obtain ⟨y,d₁,g,l⟩ := annihilator e i ℓ m n k
    obtain ⟨z,b₁⟩ := (f.mem.2 u a).2 v j₀ ⟨y,d₁⟩ (fun w => g (congrArg Subtype.val w))
    have z₁ : B (e.ad (i (A u)) (i v) - e.ad (i z) (i y)) = 0 := h b₁
    rw [map_sub,r _ v j₀,r _ y d₁,sub_eq_zero] at z₁
    exact c ((congrArg ℓ z₁).trans (l z))
  refine inner_self_eq_zero.mp (show ⟪A u,A u⟫ = 0 from ?_)
  have h₀ : ⟪R.starProjection ((A†) (A u)),u⟫ = 0 := by rw [t,inner_zero_left]
  rwa [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr a,
    ContinuousLinearMap.adjoint_inner_left] at h₀

end QINilpotent.PaperII.Short
