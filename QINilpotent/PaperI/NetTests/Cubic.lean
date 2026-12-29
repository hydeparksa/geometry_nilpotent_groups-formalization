module

public import QINilpotent.PaperI.NetTests.Equal

/-! The cubic layer bound absorbs the size of the endpoint into the total length of a relator. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup Z] [Module ℝ Z] {α : ℝ} {S : Submodule ℝ L} {f : G → Ω → Z}

theorem cubic_word_size :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w : List V, e.exp.symm (wordPoint H w) ∈ stratum e i 2 →
      ∀ R : ℝ, wordCost w ≤ R → ‖e.exp.symm (wordPoint H w)‖ ≤ (B*R)^3 := by
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  obtain ⟨A,hA⟩ := layer_bound H 2
  let B := (A:ℝ) * (C:ℝ)^3 + 1
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B,hb,fun w hw R hR => ?_⟩
  have hp := (cost_nonneg w).trans hR
  have hg := (word_bound H hC w).trans (mul_le_mul_of_nonneg_left hR C.coe_nonneg)
  have he := hA (wordPoint H w)
  rw [H.layer_eq hw,dist_comm] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hg 3)
    A.coe_nonneg).trans ?_)
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ hb (by decide : 3 ≠ 0))) (by positivity)

theorem CubicBound.word (h : CubicBound μ S α (fun y => f (e.exp y)))
    (hs : S ≤ stratum e i 2) :
    Growth μ (fun w : {w // e.exp.symm (wordPoint H w) ∈ S} => wordCost w.val)
      α (fun w => f (wordPoint H w.val)) := by
  intro l
  obtain ⟨B,hB,b⟩ := cubic_word_size H
  obtain ⟨K,hK,k⟩ := h.estimate l
  have hp := zero_lt_one.trans_le hB
  refine ⟨fun w => ?_,_,hK.scale (by positivity : 0 ≤ B^α),fun w R hR hw p hp ht => ?_⟩
  · simpa only [e.exp.apply_symm_apply] using h.all l (e.exp.symm (wordPoint H w.val))
  · have g := k _ w.property _ (one_le_mul_of_one_le_of_one_le hB hR)
      (b _ (hs w.property) R hw) p hp ht
    rw [e.exp.apply_symm_apply,Real.mul_rpow (by linarith) (by linarith),← mul_assoc,
      mul_comm (K p)] at g
    exact g

end QINilpotent.PaperI.Geometry
