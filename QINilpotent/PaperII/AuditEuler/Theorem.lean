module

public import QINilpotent.PaperII.AuditEuler.Restriction

/-! Paper II, red:euler in full positive grading. If independent first-layer pairs never commute, a fixed vector for each group element is furnished by the first layer or by the bracket of a rotation plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

variable [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

variable (hd : 2 ≤ finrank ℝ (W 0))
    (hb : ∀ x y : W 0, LinearIndependent ℝ ![x,y] → B x.val y.val ≠ 0)

include h μ hd hb

omit [IsProbabilityMeasure μ] in
theorem vector_of_bracket (g : C) : ∃ v : L, v ≠ 0 ∧ A.act g v = v := by
  let U := h.firstAction
  have act (x : W 0) : A.act g x.val = (U.act g x).val := rfl
  by_cases f : ∃ x : W 0, x ≠ 0 ∧ U.act g x = x
  · obtain ⟨x,hx,hg⟩ := f
    exact ⟨x.val,fun z => hx (Subtype.ext z),by rw [act,hg]⟩
  push Not at f
  have su : Function.Surjective (U.act g).toLinearMap := by
    intro x
    refine ⟨U.act g⁻¹ x,?_⟩
    change (U.act g * U.act g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rcases rotation_or_negation (U.metric μ) (U.act g).toLinearMap (U.isometry μ g) su f with
    ⟨x,t,hx,hg⟩ | neg
  · change U.act g (U.act g x) = t • U.act g x - x at hg
    refine ⟨B (U.act g x).val x.val,hb _ _ hx,?_⟩
    rw [h.lie,act,act,hg,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,h.alternating,smul_zero,zero_sub,h.skew x.val,neg_neg]
  · change ∀ x : W 0, U.act g x = -x at neg
    obtain ⟨x,y,hxy⟩ := independent_pair hd
    refine ⟨B x.val y.val,hb _ _ hxy,?_⟩
    rw [h.lie,act,act,neg,neg,Submodule.coe_neg,Submodule.coe_neg,map_neg B,
      LinearMap.neg_apply,map_neg,neg_neg]

theorem bracket_test : h.Fixed := h.fixed_vector μ (h.vector_of_bracket μ hd hb)

end QINilpotent.PaperII.Audit.Positive
