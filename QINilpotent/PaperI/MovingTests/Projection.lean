module

public import QINilpotent.PaperI.MovingTests.Normal

/-! On projecting to a fixed layer we retain a simultaneous positive saving in all the word tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : M →ₗ[ℝ] E) (j : ℕ) (B : ℝ)

theorem projection_estimate :
    ∀ᶠ r : ℝ in atTop, ∀ x : M, ‖Q.dil r⁻¹ x‖ ≤ B*r^(-(1/4):ℝ) →
      ‖l (Q.pr j x)‖ ≤ r^((↑(j+1 : ℕ):ℝ) - 3/20) := by
  let L := (l.comp (Q.pr j)).toContinuousLinearMap
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
      (eventually_ge_atTop (‖L‖*B))] with r hr hB x hx
  have hh := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  change ‖l (Q.pr j (Q.dil r⁻¹ x))‖ ≤ _ at hh
  rw [Q.pr_dil,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity),← mul_assoc ‖L‖ B] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB
    (by positivity : 0 ≤ r^(-(1/4):ℝ))) (by positivity : 0 ≤ r^(j+1))).trans_eq ?_)
  rw [← Real.rpow_add hr,← Real.rpow_natCast r (j+1),← Real.rpow_add hr]
  congr 1
  ring

omit [IsIsometricSMul X X] [FiniteDimensional ℝ V] in
theorem projected_checks :
    ∀ᶠ r : ℝ in atTop, ∀ {N : Submodule ℝ W} {k : ℕ} {u : List V → M},
      Checks S N (fun w => Q.dil r⁻¹ (u w)) k r (B*r^(-(1/4):ℝ)) →
      Checks S N (fun w => l (Q.pr j (u w))) k r (r^((↑(j+1 : ℕ):ℝ) - 3/20)) := by
  filter_upwards [projection_estimate Q l j B] with r h N k u t
  constructor
  · intro w v hw hv same
    rw [← map_sub,← map_sub]
    apply h
    rw [map_sub]
    exact t.equal _ _ hw hv same
  · exact fun w hw he => h _ (t.cubic w hw he)

end QINilpotent.PaperI.Moving
