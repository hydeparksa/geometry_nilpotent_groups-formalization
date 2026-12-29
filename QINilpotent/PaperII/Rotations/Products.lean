module

public import QINilpotent.PaperII.Rotations.Normaliser

/-! Orthogonal Clifford products act on the generators by twice
the elementary rotations. These products will account for all
of the skew normaliser modulo the centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem System.commutator (a b z : Z) :
    s.J a * s.J b * s.J z - s.J z * (s.J a * s.J b) =
      (2 : ℝ) • s.J (s.long.plane a b z) := by
  have t := congrArg (fun X => s.J a * X) (s.anti b z)
  have k := congrArg (fun X => X * s.J b) (s.anti a z)
  rw [mul_add,mul_smul_comm,mul_one,← mul_assoc,← mul_assoc] at t
  rw [add_mul,smul_mul_assoc,one_mul] at k
  rw [← mul_assoc (s.J z),s.long.plane_apply,map_sub,map_smul,map_smul]
  linear_combination (norm := module) t - k

theorem System.product_skew (h : s.long.dot a b = 0) : s.J a * s.J b ∈ s.short.skew := by
  have e := s.anti a b
  rw [h,mul_zero,neg_zero,zero_smul,add_eq_zero_iff_eq_neg] at e
  intro u v
  rw [mul_apply_eq_comp,s.skew a _ _,s.skew b _ _,neg_neg,← mul_apply_eq_comp,e,
    LinearMap.neg_apply,map_neg,neg_neg]

theorem System.product_action (h : s.long.dot a b = 0) :
    s.Acts (s.J a * s.J b) ((2 : ℝ) • s.long.plane a b) := by
  refine ⟨s.product_skew h,s.long.skew.smul_mem _ (s.long.plane_skew _ _),fun z => ?_⟩
  rw [s.commutator,LinearMap.smul_apply,map_smul]

def System.products : Submodule ℝ (Module.End ℝ U) :=
  Submodule.span ℝ {A | ∃ a b, s.long.dot a b = 0 ∧ A = s.J a * s.J b}

theorem System.products_le : s.products ≤ s.normaliser := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,h,rfl⟩
  exact ⟨_,s.product_action h⟩

theorem System.product_mem (h : s.long.dot a b = 0) : s.J a * s.J b ∈ s.products :=
  Submodule.subset_span ⟨a,b,h,rfl⟩

end QINilpotent.PaperII.Rotations
