module

public import QINilpotent.PaperI.VariationLinear.Compare

/-! A pure triple contributes by addition to the third reading, even if the group has step greater than three. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)

omit [FiniteDimensional ℝ V] in
theorem map_pure (A : V →ₗ[ℝ] V) (x y z : V) :
    U.act A (e.exp (H.tensor.T x y z)) = e.exp (H.tensor.T (A x) (A y) (A z)) := by
  rw [H.tensor_map (U.cont A) (U.lift A),e.exp_logHom]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem pure_mem (H : Stratified e D i c) (x y z : V) : H.tensor.T x y z ∈ stratum e i 2 :=
  mem_next_stratum x (mem_next_stratum y (mem_first_stratum e i z))

theorem pure_value (H : Stratified e D i c) (x y z : V) :
    H.truncation.z (e.exp (H.tensor.T x y z)) = H.tensor.T x y z := by
  change H.layer 2 (e.exp.symm (e.exp _)) = _
  rw [e.exp.symm_apply_apply,H.layer_eq (pure_mem H _ _ _)]

theorem pure_add (H : Stratified e D i c) (x y z : V) (g : G) :
    H.truncation.z (e.exp (H.tensor.T x y z) * g) =
      H.tensor.T x y z + H.truncation.z g := by
  have p : H.horizontal.p (e.exp (H.tensor.T x y z)) = 0 := by
    rw [H.horizontal_exp,H.tensor_eval,H.first_ad]
  have w : H.truncation.w (e.exp (H.tensor.T x y z)) = 0 := by
    ext a
    change H.second (e.exp.symm (e.exp _)) a = 0
    rw [e.exp.symm_apply_apply,H.second_eval,H.layer_zero (by decide : 2 ≠ 1) (pure_mem H x y z),
      map_zero]
  simp only [mul_z,p,w,zero_apply,map_zero,sub_zero,smul_zero,add_zero,pure_value]

theorem pure_sub (H : Stratified e D i c) (x y z : V) (g : G) :
    H.truncation.z ((e.exp (H.tensor.T x y z))⁻¹ * g) =
      H.truncation.z g - H.tensor.T x y z := by
  rw [eq_sub_iff_add_eq,add_comm,← pure_add,mul_inv_cancel_left]

end QINilpotent.PaperI.Geometry.Variation
