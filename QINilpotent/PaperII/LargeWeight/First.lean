module

public import QINilpotent.PaperII.LargeWeight.Top

/-! Evaluation on the first descendant determines the coefficient in the quadratic matrix identity. -/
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

theorem at_first (h : X ∈ rootSpace M T (-α)) (w : V) :
    r M J x w (X x) = (t * (μ (coroot α) - 2) * pair J x w) • X x +
      (2 * t * pair J (X x) w) • x := by
  let P : Submodule ℝ V :=
    { carrier := {u | r M J x u (X x) = (t * (μ (coroot α) - 2) * pair J x u) • X x +
          (2 * t * pair J (X x) u) • x}
      zero_mem' := by simp
      add_mem' := by
        intro u v a b
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add,add_apply,a,b,map_add,map_add,mul_add,mul_add,add_smul,add_smul]
        abel
      smul_mem' := by
        intro c u a
        simp only [Set.mem_ofPred_eq] at *
        rw [map_smul,smul_apply,a,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        module }
  refine d.ascending P ?_ ?_ w
  · change r M J x (J x) (X x) = _
    rw [d.paired_moment,smul_apply,d.first_weight h,smul_smul,d.top_bottom,mul_one,
      d.orthogonal h,mul_zero,zero_smul,add_zero]
  intro Z b u a
  change r M J x ((Z†) u) (X x) = _
  change r M J x u (X x) = (t * (μ (coroot α) - 2) * pair J x u) • X x +
    (2 * t * pair J (X x) u) • x at a
  rw [d.lift_moment b,br_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,a,
    d.lift_pair b,d.rev.invariant (d.high b),map_add,map_smul,map_smul,d.second h b,
    d.raised b,map_smul,d.at_top,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem balance (h : X ∈ rootSpace M T (-α)) (w : V) :
    (t * (μ (coroot α)-4) * pair J (X x) w) • x - r M J (X x) w x =
    (t * (μ (coroot α)-4) * pair J x w) • X x - r M J x w (X x) := by
  rw [eq_sub_of_add_eq (d.sum_row h w),d.at_first h]
  module

end Large

end QINilpotent.PaperII.Spherical
