module

public import QINilpotent.PaperII.Spherical.Reversal
public import QINilpotent.PaperII.ShortAxis.Top

/-! The invariant symmetric form and the scale of the coroot component of the moment. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w z : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

noncomputable def pair (J : V →L[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (innerₗ V).compl₂ J.toLinearMap

omit [FiniteDimensional ℝ V] in
theorem pair_apply (J : V →L[ℝ] V) (v w : V) : pair J v w = ⟪J w,v⟫ :=
  real_inner_comm _ _

namespace Reversal
variable (g : Reversal M J)
include g

theorem pair_symm (v w : V) : pair J v w = pair J w v := by
  rw [pair_apply,pair_apply,← g.symm,ContinuousLinearMap.adjoint_inner_left,g.symm,
    real_inner_comm]

theorem invariant (a : X ∈ derived (alg M)) (v w : V) :
    pair J v (X w) = -pair J (X v) w := by
  rw [pair_apply,pair_apply,g.twist _ a,inner_neg_left,ContinuousLinearMap.adjoint_inner_left]

theorem detect (h : ∀ w, pair J v w = 0) : v = 0 := by
  have e := h (J v)
  rw [pair_apply,g.square] at e
  exact inner_self_eq_zero.mp e

end Reversal

structure Large (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (x : V) (J : V →L[ℝ] V) (t : ℝ) : Prop extends Context M Y μ α x where
  rev : Reversal M J
  weight : 5 < μ (coroot α)
  axis : moment M x x = t • (coroot α).val
  positive : 0 < t

theorem Context.large (d : Context M Y μ α x) (g : Reversal M J) (h : 5 < μ (coroot α)) :
    ∃ t : ℝ, Large M Y μ α x J t := by
  obtain ⟨t,a,b⟩ := d.top_moment
  refine ⟨t,d,g,h,a,?_⟩
  have e := frob_nonneg (coroot α).val
  rw [frob_eq,d.torus.sym (coroot α).property] at e
  by_contra! z
  linarith [mul_nonpos_of_nonpos_of_nonneg z e]

end QINilpotent.PaperII.Spherical
