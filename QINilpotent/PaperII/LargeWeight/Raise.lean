module

public import QINilpotent.PaperII.LargeWeight.Height

/-! Propagating identities from the bottom line by simple raisings. -/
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

namespace Large
variable (d : Large M Y μ α x J t)
include d

theorem ascending (P : Submodule ℝ V) (b : J x ∈ P)
    (u : ∀ F ∈ rootSpace M T (-α), ∀ v ∈ P, (F†) v ∈ P) (v : V) : v ∈ P := by
  have e := d.source.peak_spans (P.comap J.toLinearMap) b
  have m : J (J v) ∈ P := by
    refine e ?_ (J v)
    intro i w h
    change J (i.val w) ∈ P
    rw [d.rev.twist _ (d.low i.property)]
    exact P.neg_mem (u _ i.property _ h)
  rwa [d.rev.square] at m

theorem raised (h : X ∈ rootSpace M T (-α)) : (X†) x = 0 :=
  Wall.raise_zero d.toChamber d.highest d.pos.1 h d.top

theorem second (h : X ∈ rootSpace M T (-α)) (b : Z ∈ rootSpace M T (-α)) :
    (Z†) (X x) = (dot α Z X * μ (coroot α)) • x := by
  rw [← d.mark_line b h d.line d.top,br_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    d.raised b,map_zero,sub_zero]

theorem orthogonal (h : X ∈ rootSpace M T (-α)) : pair J (X x) (J x) = 0 := by
  rw [pair_apply,d.rev.square,← ContinuousLinearMap.adjoint_inner_left,d.raised h,
    inner_zero_left]

theorem lift_moment (h : Z ∈ rootSpace M T (-α)) (w : V) :
    r M J x ((Z†) w) = br (Z†) (r M J x w) := by
  rw [d.rev.r_action d.closed d.polar (d.high h),d.raised h,map_zero,LinearMap.zero_apply,
    zero_add]

theorem lift_pair (h : Z ∈ rootSpace M T (-α)) (w : V) : pair J x ((Z†) w) = 0 := by
  rw [d.rev.invariant (d.high h),d.raised h,map_zero,LinearMap.zero_apply,neg_zero]

end Large

end QINilpotent.PaperII.Spherical
