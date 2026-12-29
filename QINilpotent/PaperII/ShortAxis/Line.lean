module

public import QINilpotent.PaperII.ShortCasimir.Scalar

/-! Modulo scalar operators the split torus is the coroot line. On the derived algebra the scalar remainder vanishes. -/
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

namespace Context
variable (d : Context M Y μ α x)
include d

theorem torus_scalar (Z : T) (z : α Z = 0) : ∃ t : ℝ, Z.val = t • 1 := by
  apply Images.scalar_operator d.toSummit (d.torus.neutral Z.property)
  intro β p X g
  rw [d.single,Set.mem_singleton_iff] at p
  subst β
  rw [br_skew,g.2,LinearMap.neg_apply,z,neg_zero,zero_smul,neg_zero]

theorem torus_parts (Z : T) : ∃ t : ℝ, Z.val = (α Z/2) • (coroot α).val + t • 1 := by
  obtain ⟨t,a⟩ := d.torus_scalar (Z - (α Z/2) • coroot α)
    (by rw [map_sub,map_smul,smul_eq_mul,coroot_value d.ne]; ring)
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,sub_eq_iff_eq_add'] at a
  exact ⟨t,a⟩

theorem axis_root (m : A ∈ alg M) (h : br (coroot α).val A = s • A) :
    A ∈ rootSpace M T ((s/2) • α) := by
  refine ⟨m,fun Z => ?_⟩
  obtain ⟨t,v⟩ := d.torus_parts Z
  rw [v,map_add br,LinearMap.add_apply,map_smul br,LinearMap.smul_apply,h,
    map_smul br,LinearMap.smul_apply,br_eq,one_mul,mul_one,sub_self,smul_zero,
    add_zero,smul_smul,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem coroot_line (m : A ∈ derived (alg M)) (a : A† = A) (z : br (coroot α).val A = 0) :
    ∃ t : ℝ, A = t • (coroot α).val := by
  have b := closed_alg d.closed
  have g := stable_alg d.closed d.polar
  have n := d.axis_root (s := 0) (b.ideal.le m) (by rwa [zero_smul])
  rw [zero_div,zero_smul] at n
  let Z : T := ⟨A,d.torus.of_neutral n a⟩
  obtain ⟨t,v⟩ := d.torus_parts Z
  change A = _ at v
  refine ⟨α Z/2,sub_eq_zero.mp ?_⟩
  apply Submodule.disjoint_def.mp (centre_disjoint g)
  · apply (mem_centre b g).mpr
    refine ⟨b.ideal.le (Submodule.sub_mem _ m (Submodule.smul_mem _ _ d.derived_coroot)),?_⟩
    intro X _
    rw [sub_eq_iff_eq_add'.mpr v,map_smul br,LinearMap.smul_apply,
      br_eq,one_mul,mul_one,sub_self,smul_zero]
  · exact Submodule.sub_mem _ m (Submodule.smul_mem _ _ d.derived_coroot)


theorem root_range (a : X ∈ rootSpace M T β) (n : X ≠ 0) : |β (coroot α)| ≤ 4 := by
  have t {γ : T →ₗ[ℝ] ℝ} (m : γ ∈ positive M Y) : |γ (coroot α)| ≤ 4 := by
    rcases Short.single_or_double d.toChamber d.single m with rfl|rfl <;>
      norm_num [coroot_value d.ne]
  by_cases z : β = 0
  · rw [z,LinearMap.zero_apply]; norm_num
  have h : β ∈ adjointWeights M T := mem_adjointWeights.mpr ⟨_,a,n⟩
  rcases (d.regular β ⟨h,z⟩).lt_or_gt with b|b
  · have g := t (γ := -β) ⟨by rwa [LinearMap.neg_apply,neg_pos],by rwa [neg_neg]⟩
    rwa [LinearMap.neg_apply,abs_neg] at g
  apply t
  refine ⟨b,mem_adjointWeights.mpr ⟨_,d.torus.adj_root d.closed d.polar a,?_⟩⟩
  exact fun e => n (by rw [← ContinuousLinearMap.adjoint_adjoint X,e,map_zero])

theorem outside_range (m : A ∈ alg M) (h : br (coroot α).val A = s • A)
    (b : 4 < |s|) : A = 0 := by
  by_contra n
  have t := d.root_range (d.axis_root m h) n
  rw [LinearMap.smul_apply,smul_eq_mul,coroot_value d.ne,div_mul_cancel₀ _ two_ne_zero] at t
  exact b.not_ge t

end Context

end QINilpotent.PaperII.Spherical
