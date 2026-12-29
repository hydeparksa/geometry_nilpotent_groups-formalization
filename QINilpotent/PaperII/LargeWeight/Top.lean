module

public import QINilpotent.PaperII.LargeWeight.Raise

/-! The top row of the moment and its first lowering. -/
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

theorem at_top (w : V) :
    r M J x w x = (t * μ (coroot α) * pair J x w) • x := by
  let P : Submodule ℝ V :=
    { carrier := {u | r M J x u x = (t * μ (coroot α) * pair J x u) • x}
      zero_mem' := by simp
      add_mem' := by
        intro u v a b
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add,add_apply,a,b,map_add,mul_add,add_smul]
      smul_mem' := by
        intro c u a
        simp only [Set.mem_ofPred_eq] at *
        rw [map_smul,smul_apply,a,map_smul,smul_eq_mul,smul_smul]
        congr 1
        ring }
  refine d.ascending P ?_ ?_ w
  · change r M J x (J x) x = _
    rw [d.paired_moment,smul_apply,d.top_weight,smul_smul,d.top_bottom,mul_one]
  intro Z h u b
  change r M J x ((Z†) u) x = _
  change r M J x u x = (t * μ (coroot α) * pair J x u) • x at b
  rw [d.lift_moment h,d.lift_pair h,br_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    b,map_smul,d.raised h,map_zero,smul_zero,sub_zero,mul_zero,zero_smul]

theorem sum_row (h : X ∈ rootSpace M T (-α)) (w : V) :
    r M J (X x) w x + r M J x w (X x) =
    (t * μ (coroot α) * pair J x w) • X x + (t * μ (coroot α) * pair J (X x) w) • x := by
  have e := apply_br (d.rev.r_action d.closed d.polar (d.low h) x w) x
  rw [d.at_top,map_smul,add_apply,d.at_top,d.rev.invariant (d.low h),mul_neg,neg_smul] at e
  rw [e]
  abel

end Large

end QINilpotent.PaperII.Spherical
