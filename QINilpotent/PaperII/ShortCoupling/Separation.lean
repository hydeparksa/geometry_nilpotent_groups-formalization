module

public import QINilpotent.PaperII.ShortCoupling.Algebra

/-! The derived action has no fixed vectors, and the horizontal copy has zero centraliser. -/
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

variable (d : Context M Y μ α x)
include d

theorem orthogonal (h : ∀ X ∈ derived (alg M), ∀ v, ⟪w,X v⟫ = 0) : w = 0 := by
  have t : w ∈ Submodule.span ℝ (vectors M μ (nodes M Y)) := by rw [d.words]; trivial
  have k (v : V) (m : v ∈ Submodule.span ℝ (vectors M μ (nodes M Y))) : ⟪w,v⟫ = 0 := by
    induction m using Submodule.span_induction with
    | mem v p =>
      obtain ⟨ν,l⟩ := p
      cases l with
      | start a =>
        have z := h _ d.derived_coroot v
        rw [mem_hSpace.mp a,real_inner_smul_right] at z
        exact (mul_eq_zero.mp z).resolve_left d.mark_positive.ne'
      | @lower _ _ β _ _ a b =>
        rw [d.single,Set.mem_singleton_iff] at a
        subst β
        exact h _ (d.low b) _
    | zero => rw [inner_zero_right]
    | add _ _ _ _ i j => rw [inner_add_right,i,j,add_zero]
    | smul _ _ _ i => rw [real_inner_smul_right,i,mul_zero]
  exact inner_self_eq_zero.mp (k w t)

theorem fixed_odd (h : ∀ X ∈ derived (alg M), X w = 0) : w = 0 := by
  apply orthogonal d
  intro X a v
  rw [← ContinuousLinearMap.adjoint_inner_left,h _ ((stable_alg d.closed d.polar).derived_stable a),
    inner_zero_left]

theorem fixed_even (m : A ∈ derived (alg M)) (h : ∀ X ∈ derived (alg M), br X A = 0) :
    A = 0 := by
  obtain ⟨t,z⟩ := d.scalar_commutant h
  have b := closed_alg d.closed
  have s := stable_alg d.closed d.polar
  apply Submodule.disjoint_def.mp (centre_disjoint s) _ _ m
  refine (mem_centre b s).mpr ⟨b.ideal.le m,fun X _ => ?_⟩
  rw [z,map_smul br,LinearMap.smul_apply,br_eq,one_mul,mul_one,sub_self,smul_zero]

include g in
theorem radical (h : ∀ u, r M J u w = 0) : w = 0 := by
  have t : J w = 0 := by
    apply orthogonal d
    intro X a v
    rw [← g.r_trace d.closed d.polar a,h,zero_mul,map_zero]
  rw [← g.square w,t,map_zero]

end Coupling

end QINilpotent.PaperII.Spherical
