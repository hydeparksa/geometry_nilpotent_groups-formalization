module

public import QINilpotent.PaperII.ShortCoupling.Separation

/-! The even copy acts by the given derived operators. The top and its first descendants have bracket of coroot height six, outside the adjoint range. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule


namespace Coupling
variable (c : ClosedGroup M) (p : PolarGroup M) (g : Reversal M J)

theorem left {X : V →L[ℝ] V} (m : X ∈ derived (alg M)) (v : V) :
    combine c g (⟨X,m⟩,0) (0,v) = (0,X v) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change br X 0 + r M J 0 v = 0
    rw [map_zero,map_zero,LinearMap.zero_apply,zero_add]
  · change X v - (0 : V →L[ℝ] V) 0 = X v
    rw [zero_apply,sub_zero]

variable (d : Context M Y μ α x)
include d g

theorem fixed (a : Space M)
    (h : ∀ X, ∀ m : X ∈ derived (alg M), combine d.closed g (⟨X,m⟩,0) a = 0) : a = 0 := by
  refine Prod.ext (Subtype.ext (fixed_even d a.1.property ?_)) (fixed_odd d ?_)
  · intro X m
    have z : br X a.1.val + r M J 0 a.2 = 0 :=
      congrArg (fun u : Space M => u.1.val) (h X m)
    rwa [map_zero,LinearMap.zero_apply,add_zero] at z
  · intro X m
    have z : X a.2 - a.1.val 0 = 0 := congrArg Prod.snd (h X m)
    rwa [map_zero,sub_zero] at z

theorem central (a : Space M) (h : ∀ v, combine d.closed g (0,v) a = 0) : a = 0 := by
  refine Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun v => ?_)) (radical g d ?_)
  · have z : (0 : V →L[ℝ] V) a.2 - a.1.val v = 0 := congrArg Prod.snd (h v)
    rwa [zero_apply,zero_sub,neg_eq_zero] at z
  · intro v
    have z : br 0 a.1.val + r M J v a.2 = 0 :=
      congrArg (fun u : Space M => u.1.val) (h v)
    rwa [map_zero,LinearMap.zero_apply,zero_add] at z

theorem simple (q : μ (coroot α) = 4) (m : β ∈ nodes M Y)
    (a : v ∈ hSpace T μ) (b : w ∈ hSpace T (μ-β)) :
    combine d.closed g (0,v) (0,w) = 0 := by
  rw [d.single,Set.mem_singleton_iff] at m
  subst β
  have t : br (coroot α).val (r M J v w) = (6:ℝ) • r M J v w := by
    rw [g.r_action d.closed d.polar d.derived_coroot,mem_hSpace.mp a,mem_hSpace.mp b,
      LinearMap.sub_apply,q,coroot_value d.ne,map_smul,LinearMap.smul_apply,map_smul]
    module
  have z := d.outside_range ((closed_alg d.closed).ideal.le (g.r_mem v w)) t (by norm_num)
  refine Prod.ext (Subtype.ext ?_) ?_
  · change br 0 0 + r M J v w = 0
    rw [map_zero,z,zero_add]
  · change (0 : V →L[ℝ] V) w - (0 : V →L[ℝ] V) v = 0
    rw [zero_apply,zero_apply,sub_zero]

end Coupling

end QINilpotent.PaperII.Spherical
