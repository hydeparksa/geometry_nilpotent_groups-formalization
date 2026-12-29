module

public import QINilpotent.PaperI.LoopQuadratic.Steps

/-! A bounded fresh letter and its product with a sublinear incoming field. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {B : Set G} {u v : G → G → Ω → ℝ}
variable [TopologicalSpace G] (O : Origins μ G)
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {x : G → Ω → U} {y : G → Ω → V}
    (hB : IsCompact B) (hy : OnCompacts μ y) (l : Dual ℝ V)
    (hx : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω)) (r : Dual ℝ U)
    (sm : Small B (fun g => lpNorm (fun ω => r (x g ω)) (2*2) μ))

namespace StepCost
include hB hy

theorem shift : StepCost μ B (fun g h ω => l (y h (O.move g ω))) := by
  obtain ⟨K,hK,k⟩ := hy.bound l hB
  refine ⟨fun g h => (hy.all l h).shift (O.mp g),⟨K,hK,?_⟩,?_⟩
  · intro n hn g hg h hh p hp ht
    rw [lp_shift p (hy.all l h) (O.mp g)]
    exact (k h hh p hp ht).trans (le_mul_of_one_le_right (hK.nonneg p) (by exact_mod_cast hn))
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K 2 / ε))]
    with n hn g hg h hh
  rw [lp_shift 2 (hy.all l h) (O.mp g),mul_comm]
  exact (k h hh 2 le_rfl (by norm_num)).trans ((div_le_iff₀ he).mp hn)

include hx add sm in
theorem pair : StepCost μ B (fun g h ω => r (x g ω) * l (y h (O.move g ω))) := by
  obtain ⟨K,hK,k⟩ := hy.bound l hB
  obtain ⟨J,hJ,j⟩ := hx.word_power add r _ hB
  refine ⟨fun g h => (hx.all r g).smul ((hy.all l h).shift (O.mp g)),⟨_,holder hJ hK,?_⟩,?_⟩
  · intro n hn g hg h hh p hp ht
    have hp' := hp.trans (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2))
    have hj := j _ hn _ hg _ hp' (finite_twice ht)
    rw [Real.rpow_one] at hj
    refine (lp_smul (hx.all r g) ((hy.all l h).shift (O.mp g)) ht).trans ?_
    rw [lp_shift _ (hy.all l h) (O.mp g),mul_right_comm (J _)]
    exact mul_le_mul hj (k h hh _ hp' (finite_twice ht)) lpNorm_nonneg
      (mul_nonneg (hJ.nonneg _) (by positivity))
  intro ε he
  have hp : (2:ℝ≥0∞) ≤ 2*2 := by norm_num
  have hc : 0 < K (2*2) + 1 := by linarith [hK.nonneg (2*2)]
  filter_upwards [sm (ε / (K (2*2) + 1)) (by positivity)] with n hn g hg h hh
  refine (lp_smul (hx.all r g) ((hy.all l h).shift (O.mp g)) (by norm_num : (2:ℝ≥0∞) ≠ ∞)).trans ?_
  rw [lp_shift _ (hy.all l h) (O.mp g)]
  have hi := (k h hh _ hp (by norm_num)).trans (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul (hn g hg) hi lpNorm_nonneg (by positivity)).trans ?_
  rw [mul_right_comm,div_mul_cancel₀ _ hc.ne']

end StepCost

end QINilpotent.PaperI.Loops
